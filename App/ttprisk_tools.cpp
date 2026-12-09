/*
 ttprisk-ore-tools: the fork's companion program for the TTPrisk engine (Epic 8 story 8.1). It links ORE's
 libraries and changes none of them (fork policy, X15). One mode per run, in one working directory <dir>:
   state-dump       pathdata.bin                      -> states.f64, states.json
   moments          package/, lattice.json            -> moments.f64, moments.json
   bridge-factors   package/, lattice.json, grid.json -> bridge_factors.f64, grid_factors.f64, factors.json
   driver-loadings  package/, days.json, drivers.json -> driver_loadings.f64, loadings.json
 state-dump converts ORE's state-path archive (amcPathDataOutput) to little-endian float64 with a JSON header.
 The model modes check the model-inputs/1 package (every file against manifest.json, manifest.json against
 package.sha256), build ORE's cross-asset model with its parameters fixed and evaluate the pinned
 CrossAssetStateProcess (Discretization Exact): moments writes A, c and Sigma of every lattice step and from every
 lattice point to its interval's end (A and c from the affine expectation at 0 and the unit vectors) with the
 structural null basis; bridge-factors the conditional mean X(u_k) = M_prev X(u_k-1) + M_end X(t_b) + m0 and the
 residual factor L on the support S_k, and per grid interval G with G G' = Sigma (binary128 conditioning and
 equilibrated eigendecompositions); driver-loadings (F34) per day A, c, B = Cov(X(d), dW_d) and
 E = Cov(X(d), zeta_d) by Gauss-Legendre quadrature in binary128, with |Sigma - BB' - EE'|_F / |Sigma|_F.
 binary128 values are rounded once to nearest float64. Rows are in ORE's state order, named in the header.
 Structural rule: for LGM1F rates and Black-Scholes FX and equities under the LGM measure, dX = F X dt + b dt +
 D dW with corr(dW) = C and F coupling a rate state into the states that carry its short rate (H_i'). On each
 parameter piece the span of A(r, t_b) D(r) dW is Y + sum_G M_G Y (Y = range(D C); M_G maps the rate rows of a
 group G with one H function to their coupled states); it is transition-invariant, so an interval's span is its
 pieces' sum and S_k = R_1 cap R_2. Spans are exact rationals of the parameter values (no eigenvalue cut-off).
 Exit codes: 0 done; 2 usage; 3 input missing or invalid; 4 model outside that class; 5 numerical failure
 (bridge_numerical_failure, deterministic_direction_varies).
 Committed to the fork's ttprisk/1.8.17 branch as App/ttprisk_tools.cpp; the engine's docker/kernel.lock lists
 the commit among its patches (budget category ttprisk_ore_tools).
 Copyright (C) 2026 TTL. Licensed as ORE, under the Modified BSD License.
*/

#include <orea/engine/pathdata.hpp>
#include <ored/configuration/conventions.hpp>
#include <ored/configuration/curveconfigurations.hpp>
#include <ored/marketdata/csvloader.hpp>
#include <ored/marketdata/todaysmarket.hpp>
#include <ored/marketdata/todaysmarketparameters.hpp>
#include <ored/model/crossassetmodelbuilder.hpp>
#include <ored/model/crossassetmodeldata.hpp>
#include <ored/utilities/parsers.hpp>
#include <ored/utilities/to_string.hpp>
#include <ored/utilities/xmlutils.hpp>
#include <ql/time/daycounters/actualactual.hpp>
#include <qle/models/crossassetmodel.hpp>

#include <boost/archive/binary_iarchive.hpp>
#include <boost/math/constants/constants.hpp>
#include <boost/multiprecision/cpp_bin_float.hpp>
#include <boost/multiprecision/cpp_int.hpp>
#include <boost/property_tree/json_parser.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace fs = std::filesystem;
static_assert(std::endian::native == std::endian::little, "the outputs are little-endian float64");

namespace {

using Q = boost::multiprecision::cpp_bin_float_quad;
using R = boost::multiprecision::cpp_rational;
using Tree = boost::property_tree::ptree;
using AT = QuantExt::CrossAssetModel::AssetType;
using QuantLib::Date;

struct ToolError {
    int code;
    std::string message;
};

[[noreturn]] void fail(int code, const std::string& message) { throw ToolError{code, message}; }

// ---- SHA-256 (FIPS 180-4), for the package check and the output digests ------------------------------------
class Sha256 {
public:
    Sha256() { reset(); }
    void update(const unsigned char* data, std::size_t n) {
        for (std::size_t i = 0; i < n; ++i) {
            block_[used_++] = data[i];
            if (used_ == 64) {
                compress();
                used_ = 0;
            }
        }
        bits_ += static_cast<std::uint64_t>(n) * 8;
    }
    std::string hex() {
        const std::uint64_t bits = bits_;
        unsigned char pad[72] = {0x80};
        update(pad, 1 + (119 - used_) % 64);
        for (int i = 7; i >= 0; --i) pad[64 + 7 - i] = static_cast<unsigned char>(bits >> (8 * i));
        update(pad + 64, 8);
        std::string out;
        for (std::uint32_t word : h_)
            for (int i = 28; i >= 0; i -= 4) out += "0123456789abcdef"[(word >> i) & 0xf];
        reset();
        return out;
    }

private:
    void reset() {
        h_ = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
        used_ = 0;
        bits_ = 0;
    }
    static std::uint32_t rotr(std::uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
    void compress() {
        static const std::uint32_t k[64] = {
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
            0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
            0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
            0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
            0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
            0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
            0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
        std::uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = (std::uint32_t(block_[4 * i]) << 24) | (std::uint32_t(block_[4 * i + 1]) << 16) |
                   (std::uint32_t(block_[4 * i + 2]) << 8) | std::uint32_t(block_[4 * i + 3]);
        for (int i = 16; i < 64; ++i) {
            std::uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            std::uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        std::array<std::uint32_t, 8> v = h_;
        for (int i = 0; i < 64; ++i) {
            std::uint32_t s1 = rotr(v[4], 6) ^ rotr(v[4], 11) ^ rotr(v[4], 25);
            std::uint32_t ch = (v[4] & v[5]) ^ (~v[4] & v[6]);
            std::uint32_t t1 = v[7] + s1 + ch + k[i] + w[i];
            std::uint32_t s0 = rotr(v[0], 2) ^ rotr(v[0], 13) ^ rotr(v[0], 22);
            std::uint32_t mj = (v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2]);
            std::uint32_t t2 = s0 + mj;
            v = {t1 + t2, v[0], v[1], v[2], v[3] + t1, v[4], v[5], v[6]};
        }
        for (int i = 0; i < 8; ++i) h_[i] += v[i];
    }
    std::array<std::uint32_t, 8> h_;
    unsigned char block_[64];
    std::size_t used_;
    std::uint64_t bits_;
};

std::string readFile(const fs::path& p) {
    std::ifstream in(p, std::ios::binary);
    if (!in) fail(3, "input missing: " + p.filename().string());
    std::ostringstream s;
    s << in.rdbuf();
    return s.str();
}

std::string sha256Of(const std::string& bytes) {
    Sha256 h;
    h.update(reinterpret_cast<const unsigned char*>(bytes.data()), bytes.size());
    return h.hex();
}

std::string roundTrip(double x) { // shortest round-trip text, every header number
    char buf[64];
    return std::string(buf, std::to_chars(buf, buf + sizeof(buf), x).ptr);
}

Tree readJson(const fs::path& p) {
    std::istringstream in(readFile(p));
    Tree t;
    try {
        boost::property_tree::read_json(in, t);
    } catch (const std::exception& e) {
        fail(3, p.filename().string() + " is not JSON: " + e.what());
    }
    return t;
}

const Tree& child(const Tree& t, const std::string& key, const std::string& file) {
    auto found = t.get_child_optional(key);
    if (!found) fail(3, file + " has no " + key);
    return *found;
}

std::vector<std::string> strings(const Tree& t, const std::string& key, const std::string& file) {
    std::vector<std::string> out;
    for (const auto& item : child(t, key, file)) out.push_back(item.second.data());
    return out;
}

Date dateAt(const Tree& t, const std::string& key, const std::string& file) {
    try {
        return ore::data::parseDate(t.get<std::string>(key));
    } catch (const std::exception&) {
        fail(3, file + ": " + key + " is not a date");
    }
}

// ---- the model-inputs/1 package check --------------------------------------------------------------------
// package/manifest.json is {"files": {"<name>": "<sha256>", ...}, "format": "model-inputs/1"} written by the
// engine; package/package.sha256 holds the SHA-256 of manifest.json's bytes (ModelInputPackage.manifest_sha256).
// Every name is a plain file name (letters, digits, '.', '_' and '-', not starting with '.'), never a path.
bool plainName(const std::string& name) {
    return !name.empty() && name[0] != '.' && std::all_of(name.begin(), name.end(), [](char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '.' || c == '_' || c == '-';
    });
}

void checkPackage(const fs::path& dir) {
    const fs::path pkg = dir / "package";
    const std::string manifest = readFile(pkg / "manifest.json");
    std::string expected = readFile(pkg / "package.sha256");
    expected.erase(std::remove_if(expected.begin(), expected.end(), ::isspace), expected.end());
    if (sha256Of(manifest) != expected)
        fail(3, "package hash mismatch: manifest.json is not the package named by package.sha256");
    const Tree m = readJson(pkg / "manifest.json");
    if (m.get<std::string>("format", "") != "model-inputs/1") fail(3, "package manifest.json is not model-inputs/1");
    std::map<std::string, std::string> files;
    for (const auto& [name, digest] : child(m, "files", "package manifest.json")) {
        if (!plainName(name)) fail(3, "package manifest.json names " + name + ", which is not a plain file name");
        files[name] = digest.data();
    }
    for (const char* name : {"simulation.xml", "todaysmarket.xml", "curveconfig.xml", "conventions.xml",
                             "market.txt", "fixings.txt", "asof.json"})
        if (!files.count(name)) fail(3, std::string("package manifest.json does not list ") + name);
    for (const auto& [name, digest] : files)
        if (sha256Of(readFile(pkg / name)) != digest)
            fail(3, "package file " + name + " does not match its SHA-256 in manifest.json");
}

// ---- outputs: little-endian float64 with a running SHA-256; binary128 is rounded once to nearest -----------
struct Writer {
    std::ofstream out;
    Sha256 hash;
    std::uint64_t count = 0;
    std::string name;
    explicit Writer(const fs::path& p) : out(p, std::ios::binary | std::ios::trunc), name(p.filename().string()) {
        if (!out) fail(3, "cannot write " + name);
    }
    void put(double x) {
        unsigned char b[8];
        std::memcpy(b, &x, 8);
        out.write(reinterpret_cast<const char*>(b), 8);
        hash.update(b, 8);
        ++count;
    }
    void put(const Q& x) { put(x.convert_to<double>()); }
    std::string close() { // the data descriptor of the header
        out.close();
        if (!out) fail(3, "cannot write " + name);
        return "{\"name\":\"" + name + "\",\"values\":" + std::to_string(count) + ",\"sha256\":\"" + hash.hex() + "\"}";
    }
};

void writeText(const fs::path& p, const std::string& text) {
    std::ofstream h(p, std::ios::binary | std::ios::trunc);
    h << text;
    if (!h) fail(3, "cannot write " + p.filename().string());
}

std::string shape(std::initializer_list<std::size_t> dims) {
    std::string s = "[";
    for (auto it = dims.begin(); it != dims.end(); ++it) s += (it == dims.begin() ? "" : ",") + std::to_string(*it);
    return s + "]";
}

// ---- state-dump ---------------------------------------------------------------------------------------------
int stateDump(const fs::path& dir) {
    ore::analytics::PathData data;
    {
        std::ifstream in(dir / "pathdata.bin", std::ios::binary);
        if (!in) fail(3, "input missing: pathdata.bin");
        try {
            boost::archive::binary_iarchive ia(in, boost::archive::no_header);
            ia >> data;
        } catch (const std::exception& e) {
            fail(3, std::string("pathdata.bin is not ORE's state-path archive: ") + e.what());
        }
    }
    const std::size_t times = data.paths.size();
    const std::size_t states = times ? data.paths.front().size() : 0;
    const std::size_t samples = (times && states) ? data.paths.front().front().size() : 0;
    if (data.pathTimes.size() != times) fail(3, "pathdata.bin: pathTimes and paths differ in length");
    // A buffer kind is all empty or all valuation date plus path times; its header shape is what is written.
    auto columns = [&](const std::vector<std::vector<std::vector<double>>>& b, const char* name) -> std::size_t {
        const bool filled = !b.empty() && !b.front().empty();
        for (const auto& per : b) {
            if (per.empty() == filled || (filled && per.size() != times + 1))
                fail(3, std::string("pathdata.bin: ") + name + " is not valuation date plus path times throughout");
            for (const auto& v : per)
                if (v.size() != samples)
                    fail(3, std::string("pathdata.bin: ") + name + " sample count differs from paths");
        }
        return filled ? times + 1 : 0;
    };
    const std::size_t fxCols = columns(data.fxBuffer, "fxBuffer"), irCols = columns(data.irStateBuffer, "irStateBuffer");
    const std::size_t nfx = fxCols ? data.fxBuffer.size() : 0, nccy = irCols ? data.irStateBuffer.size() : 0;

    Writer w(dir / "states.f64");
    // paths: [time, state, sample]; the valuation date is not in ORE's path times (it starts at the first date)
    for (std::size_t t = 0; t < times; ++t) {
        if (data.paths[t].size() != states) fail(3, "pathdata.bin: state count differs between path times");
        for (std::size_t k = 0; k < states; ++k) {
            const auto& rv = data.paths[t][k];
            if (rv.size() != samples) fail(3, "pathdata.bin: sample count differs between states");
            for (std::size_t p = 0; p < samples; ++p) w.put(rv[p]);
        }
    }
    const std::uint64_t fxOffset = w.count * 8;
    for (std::size_t i = 0; i < nfx; ++i)
        for (const auto& v : data.fxBuffer[i])
            for (double x : v) w.put(x);
    const std::uint64_t irOffset = w.count * 8;
    for (std::size_t i = 0; i < nccy; ++i)
        for (const auto& v : data.irStateBuffer[i])
            for (double x : v) w.put(x);
    const std::uint64_t values = w.count;
    const std::string digest = w.hash.hex();
    w.out.close();
    if (!w.out) fail(3, "cannot write states.f64");

    std::ostringstream j;
    j << "{\"format\":\"ttprisk.ore-state-dump\",\"formatVersion\":1,\"byteOrder\":\"little\",\"dtype\":\"float64\","
      << "\"source\":\"pathdata.bin\",\"sourceSha256\":\"" << sha256Of(readFile(dir / "pathdata.bin")) << "\","
      << "\"samples\":" << samples << ",\"states\":" << states << ",\"pathTimes\":[";
    for (std::size_t t = 0; t < times; ++t) j << (t ? "," : "") << roundTrip(data.pathTimes[t]);
    j << "],\"arrays\":["
      << "{\"name\":\"paths\",\"layout\":\"time,state,sample\",\"offset\":0,\"shape\":" << shape({times, states, samples})
      << "},{\"name\":\"fx\",\"layout\":\"fx,time,sample\",\"offset\":" << fxOffset
      << ",\"shape\":" << shape({nfx, fxCols, nfx ? samples : 0})
      << ",\"note\":\"exp of the log FX state; time 0 is the valuation date\""
      << "},{\"name\":\"irState\",\"layout\":\"currency,time,sample\",\"offset\":" << irOffset
      << ",\"shape\":" << shape({nccy, irCols, nccy ? samples : 0})
      << ",\"note\":\"the LGM state; time 0 is the valuation date\"}],"
      << "\"values\":" << values << ",\"statesSha256\":\"" << digest << "\"}\n";
    writeText(dir / "states.json", j.str());
    return 0;
}

// ---- binary128 matrices -------------------------------------------------------------------------------------
struct M {
    std::size_t r = 0, c = 0;
    std::vector<Q> v;
    M() = default;
    M(std::size_t rows, std::size_t cols) : r(rows), c(cols), v(rows * cols, Q(0)) {}
    Q& operator()(std::size_t i, std::size_t j) { return v[i * c + j]; }
    const Q& operator()(std::size_t i, std::size_t j) const { return v[i * c + j]; }
};

M mul(const M& a, const M& b) {
    M out(a.r, b.c);
    for (std::size_t i = 0; i < a.r; ++i)
        for (std::size_t k = 0; k < a.c; ++k)
            if (a(i, k) != 0)
                for (std::size_t j = 0; j < b.c; ++j) out(i, j) += a(i, k) * b(k, j);
    return out;
}

M tr(const M& a) {
    M out(a.c, a.r);
    for (std::size_t i = 0; i < a.r; ++i)
        for (std::size_t j = 0; j < a.c; ++j) out(j, i) = a(i, j);
    return out;
}

M lin(const M& a, const Q& s, const M& b) { // a + s b
    M out = a;
    for (std::size_t i = 0; i < out.v.size(); ++i) out.v[i] += s * b.v[i];
    return out;
}

template <class... V> void put(Writer& w, const V&... vectors) { // binary128 vectors, in order
    (..., [&](const std::vector<Q>& x) { for (const Q& e : x) w.put(e); }(vectors));
}

// Jacobi eigendecomposition of the symmetric a (cyclic sweeps to binary128 precision): eigenvalues in
// descending order, each eigenvector's largest component positive.
std::pair<std::vector<Q>, M> eigen(M a) {
    const std::size_t n = a.r;
    M v(n, n);
    for (std::size_t i = 0; i < n; ++i) v(i, i) = 1;
    const Q eps = std::numeric_limits<Q>::epsilon();
    for (int sweep = 0;; ++sweep) {
        Q off = 0, all = 0;
        for (std::size_t i = 0; i < n; ++i)
            for (std::size_t j = 0; j < n; ++j) (i == j ? all : off) += a(i, j) * a(i, j);
        if (off == 0) break;
        if (sweep == 100) fail(5, "bridge_numerical_failure: the binary128 eigendecomposition did not converge");
        const Q tiny = sqrt(all + off) * eps * Q(1e-6); // below binary128's resolution of the matrix
        for (std::size_t p = 0; p < n; ++p)
            for (std::size_t q = p + 1; q < n; ++q) {
                if (abs(a(p, q)) <= tiny) {
                    a(p, q) = a(q, p) = 0;
                    continue;
                }
                const Q theta = (a(q, q) - a(p, p)) / (2 * a(p, q));
                const Q t = (theta >= 0 ? Q(1) : Q(-1)) / (abs(theta) + sqrt(theta * theta + 1));
                const Q cs = 1 / sqrt(t * t + 1), sn = t * cs;
                for (std::size_t k = 0; k < n; ++k) {
                    const Q kp = a(k, p), kq = a(k, q);
                    a(k, p) = cs * kp - sn * kq;
                    a(k, q) = sn * kp + cs * kq;
                }
                for (std::size_t k = 0; k < n; ++k) {
                    const Q pk = a(p, k), qk = a(q, k);
                    a(p, k) = cs * pk - sn * qk;
                    a(q, k) = sn * pk + cs * qk;
                    const Q vp = v(k, p), vq = v(k, q);
                    v(k, p) = cs * vp - sn * vq;
                    v(k, q) = sn * vp + cs * vq;
                }
            }
    }
    std::vector<std::size_t> order(n);
    for (std::size_t i = 0; i < n; ++i) order[i] = i;
    std::sort(order.begin(), order.end(), [&](std::size_t x, std::size_t y) {
        return a(x, x) > a(y, y) || (a(x, x) == a(y, y) && x < y);
    });
    std::vector<Q> values(n);
    M vectors(n, n);
    for (std::size_t j = 0; j < n; ++j) {
        values[j] = a(order[j], order[j]);
        std::size_t big = 0;
        for (std::size_t i = 0; i < n; ++i)
            if (abs(v(i, order[j])) > abs(v(big, order[j]))) big = i;
        const Q sign = v(big, order[j]) < 0 ? -1 : 1;
        for (std::size_t i = 0; i < n; ++i) vectors(i, j) = sign * v(i, order[j]);
    }
    return {values, vectors};
}

// The covariance s (n x n) on the support with orthonormal basis p (n x r): its factor F (n x r, F F' = s on the
// support) and its inverse on the support, from the equilibrated symmetric eigendecomposition of p' s p. Every
// eigenvalue is kept; one <= 0 is a numerical failure (the exact support rules it out mathematically).
std::pair<M, M> supportFactor(const M& s, const M& p, const std::string& what) {
    const std::size_t r = p.c;
    M t = mul(mul(tr(p), s), p), d(r, r), dinv(r, r), root(r, r), invl(r, r);
    for (std::size_t i = 0; i < r; ++i) {
        if (!(t(i, i) > 0))
            fail(5, "bridge_numerical_failure: " + what + ": a support direction has no positive variance");
        d(i, i) = 1 / sqrt(t(i, i));
        dinv(i, i) = sqrt(t(i, i));
    }
    auto [lambda, qv] = eigen(mul(mul(d, t), d));
    for (std::size_t i = 0; i < r; ++i) {
        if (!(lambda[i] > 0))
            fail(5, "bridge_numerical_failure: " + what + ": a binary128 support eigenvalue is not positive");
        root(i, i) = sqrt(lambda[i]);
        invl(i, i) = 1 / lambda[i];
    }
    const M dq = mul(d, qv);
    return {mul(mul(mul(p, dinv), qv), root), mul(mul(p, mul(mul(dq, invl), tr(dq))), tr(p))};
}

// ---- exact rational subspaces, in reduced row echelon form --------------------------------------------------
using RV = std::vector<R>;

struct Span {
    std::size_t n = 0;
    std::vector<RV> rows;
    std::vector<std::size_t> pivots;
    void add(RV x) {
        for (std::size_t i = 0; i < rows.size(); ++i)
            if (x[pivots[i]] != 0) {
                const R f = x[pivots[i]];
                for (std::size_t j = 0; j < n; ++j) x[j] -= f * rows[i][j];
            }
        const std::size_t p = std::find_if(x.begin(), x.end(), [](const R& e) { return e != 0; }) - x.begin();
        if (p == n) return;
        const R f = x[p];
        for (auto& e : x) e /= f;
        for (auto& row : rows)
            if (row[p] != 0) {
                const R g = row[p];
                for (std::size_t j = 0; j < n; ++j) row[j] -= g * x[j];
            }
        rows.push_back(x);
        pivots.push_back(p);
    }
    void add(const Span& s) {
        for (const auto& row : s.rows) add(row);
    }
    Span perp() const { // the exact orthogonal complement
        Span out{n, {}, {}};
        for (std::size_t f = 0; f < n; ++f) {
            if (std::find(pivots.begin(), pivots.end(), f) != pivots.end()) continue;
            RV x(n, R(0));
            x[f] = 1;
            for (std::size_t i = 0; i < rows.size(); ++i) x[pivots[i]] = -rows[i][f];
            out.add(x);
        }
        return out;
    }
};

Q toQ(const R& x) { return Q(boost::multiprecision::numerator(x)) / Q(boost::multiprecision::denominator(x)); }

// An orthonormal basis (columns, n x dim) of the exact span: modified Gram-Schmidt in binary128, twice.
M orth(const Span& s) {
    M out(s.n, s.rows.size());
    for (std::size_t k = 0; k < s.rows.size(); ++k) {
        std::vector<Q> x(s.n);
        for (std::size_t i = 0; i < s.n; ++i) x[i] = toQ(s.rows[k][i]);
        for (int pass = 0; pass < 2; ++pass)
            for (std::size_t j = 0; j < k; ++j) {
                Q dot = 0;
                for (std::size_t i = 0; i < s.n; ++i) dot += out(i, j) * x[i];
                for (std::size_t i = 0; i < s.n; ++i) x[i] -= dot * out(i, j);
            }
        Q norm = 0;
        for (const Q& e : x) norm += e * e;
        for (std::size_t i = 0; i < s.n; ++i) out(i, k) = x[i] / sqrt(norm);
    }
    return out;
}

// ---- the model: ORE's cross-asset model built from the package, its state process and its structure --------
struct Moments {
    M A, S;
    std::vector<Q> c;
};

struct Model {
    QuantLib::ext::shared_ptr<QuantExt::CrossAssetModel> cam;
    QuantLib::ext::shared_ptr<QuantExt::CrossAssetStateProcess> process;
    Date asof;
    QuantLib::DayCounter dc;
    std::string packageSha;
    std::size_t n = 0, nIr = 0;
    std::vector<std::string> labels;
    std::vector<std::pair<AT, std::size_t>> comp; // per state: asset type and component index
    std::vector<std::size_t> brownian;            // per state: its Brownian
    std::vector<int> group;                       // per rate component: its H-function group
    std::vector<RV> coupling;                     // per rate component: the states its short rate drives (+-1)
    std::vector<double> breaks;                   // the parameters' time grids, sorted, positive
    std::map<std::size_t, Span> pieceSpans;

    double time(const Date& d) const { return dc.yearFraction(asof, d); }

    double vol(std::size_t s, double t) const {
        auto [type, i] = comp[s];
        if (type == AT::IR) return cam->irlgm1f(i)->alpha(t);
        return type == AT::FX ? cam->fxbs(i)->sigma(t) : cam->eqbs(i)->sigma(t);
    }

    Moments moments(double s, double u, bool covariance = true) const {
        QuantLib::Array x(n, 0.0);
        const QuantLib::Array e0 = process->expectation(s, x, u - s);
        Moments m{M(n, n), M(n, n), std::vector<Q>(n)};
        for (std::size_t j = 0; j < n; ++j) {
            x[j] = 1.0;
            const QuantLib::Array ej = process->expectation(s, x, u - s);
            x[j] = 0.0;
            for (std::size_t i = 0; i < n; ++i) m.A(i, j) = Q(ej[i]) - Q(e0[i]);
        }
        const QuantLib::Matrix cov = covariance ? process->covariance(s, x, u - s) : QuantLib::Matrix(n, n, 0.0);
        for (std::size_t i = 0; i < n; ++i) {
            m.c[i] = e0[i];
            for (std::size_t j = 0; j < n; ++j) m.S(i, j) = cov[i][j];
        }
        return m;
    }

    // The structural span of piece k of the parameters' time grids, Y + sum_G M_G Y, exactly; n + 1 interior
    // points catch a volatility that varies inside the piece.
    const Span& pieceSpan(std::size_t k) {
        if (auto found = pieceSpans.find(k); found != pieceSpans.end()) return found->second;
        const double lo = k == 0 ? 0.0 : breaks[k - 1], hi = k < breaks.size() ? breaks[k] : lo + 1.0;
        const QuantLib::Matrix& corr = cam->correlation();
        Span span{n, {}, {}};
        std::vector<std::vector<double>> seen;
        for (std::size_t m = 1; m <= n + 1; ++m) {
            std::vector<double> d(n);
            for (std::size_t s = 0; s < n; ++s) d[s] = vol(s, lo + (hi - lo) * double(m) / double(n + 2));
            if (std::find(seen.begin(), seen.end(), d) != seen.end()) continue;
            seen.push_back(d);
            for (std::size_t b = 0; b < n; ++b) { // column b of D C, then its coupled image per H group
                RV y(n, R(0));
                for (std::size_t s = 0; s < n; ++s) y[s] = R(d[s]) * R(corr[brownian[s]][b]);
                for (int g = 0; g < int(nIr); ++g) {
                    RV z(n, R(0));
                    for (std::size_t i = 0; i < nIr; ++i)
                        if (group[i] == g)
                            for (std::size_t s = 0; s < n; ++s) z[s] += y[cam->pIdx(AT::IR, i)] * coupling[i][s];
                    span.add(z);
                }
                span.add(y);
            }
        }
        return pieceSpans.emplace(k, span).first->second;
    }

    // The structural span of the transition over [s, u]: the sum of the spans of the pieces it overlaps.
    Span span(double s, double u) {
        Span out{n, {}, {}};
        for (std::size_t k = 0; k <= breaks.size(); ++k) {
            const double lo = k == 0 ? -1e300 : breaks[k - 1], hi = k < breaks.size() ? breaks[k] : 1e300;
            if (lo < u && hi > s) out.add(pieceSpan(k));
        }
        return out;
    }

    // The orthonormal null basis of [s, u]'s transition covariance; variance on it is an inconsistency.
    M nullBasis(double s, double u, const M& sigma) {
        const M nb = orth(span(s, u).perp());
        Q trace = 0, worst = 0;
        for (std::size_t i = 0; i < n; ++i) trace += abs(sigma(i, i));
        for (const Q& x : mul(mul(tr(nb), sigma), nb).v) worst = std::max(worst, Q(abs(x)));
        if (worst > Q(1e-12) * trace)
            fail(5, "deterministic_direction_varies: a structural null direction carries variance");
        return nb;
    }
};

Model loadModel(const fs::path& dir) {
    checkPackage(dir);
    const fs::path p = dir / "package";
    Model m;
    m.packageSha = sha256Of(readFile(p / "manifest.json"));
    m.asof = dateAt(readJson(p / "asof.json"), "valuationDate", "asof.json");
    try {
        QuantLib::Settings::instance().evaluationDate() = m.asof;
        auto conventions = QuantLib::ext::make_shared<ore::data::Conventions>();
        conventions->fromFile((p / "conventions.xml").string());
        ore::data::InstrumentConventions::instance().setConventions(conventions);
        auto curves = QuantLib::ext::make_shared<ore::data::CurveConfigurations>();
        curves->fromFile((p / "curveconfig.xml").string());
        auto params = QuantLib::ext::make_shared<ore::data::TodaysMarketParameters>();
        params->fromFile((p / "todaysmarket.xml").string());
        auto loader = QuantLib::ext::make_shared<ore::data::CSVLoader>();
        loader->fromFiles((p / "market.txt").string(), (p / "fixings.txt").string());
        QuantLib::ext::shared_ptr<ore::data::Market> market =
            QuantLib::ext::make_shared<ore::data::TodaysMarket>(m.asof, params, loader, curves);
        auto data = QuantLib::ext::make_shared<ore::data::CrossAssetModelData>();
        data->fromFile((p / "simulation.xml").string());
        const std::string def = ore::data::Market::defaultConfiguration;
        ore::data::CrossAssetModelBuilder builder(market, data, def, def, def, def, def, def, true);
        m.cam = *builder.model();
        ore::data::XMLDocument sim((p / "simulation.xml").string());
        auto* parameters = ore::data::XMLUtils::getChildNode(sim.getFirstNode("Simulation"), "Parameters");
        const std::string dc = parameters ? ore::data::XMLUtils::getChildValue(parameters, "DayCounter", false) : "";
        m.dc = dc.empty() ? QuantLib::DayCounter(QuantLib::ActualActual(QuantLib::ActualActual::ISDA))
                          : ore::data::parseDayCounter(dc);
    } catch (const std::exception& e) {
        fail(3, std::string("the package does not build ORE's cross-asset model: ") + e.what());
    }
    const auto& cam = *m.cam;
    using MT = QuantExt::CrossAssetModel::ModelType;
    for (AT t : {AT::INF, AT::CR, AT::COM, AT::CrState})
        if (cam.components(t) != 0)
            fail(4, "the model has inflation, credit or commodity components; the structural rule covers rates, "
                    "FX and equities");
    if (cam.measure() != QuantExt::IrModel::Measure::LGM ||
        cam.discretization() != QuantExt::CrossAssetModel::Discretization::Exact)
        fail(4, "the model is not pinned to the LGM measure and Discretization Exact");
    m.n = cam.dimension();
    m.nIr = cam.components(AT::IR);
    m.labels.resize(m.n);
    m.comp.resize(m.n);
    m.brownian.resize(m.n);
    const std::string base = cam.irlgm1f(0)->currency().code();
    for (AT t : {AT::IR, AT::FX, AT::EQ})
        for (std::size_t i = 0; i < cam.components(t); ++i) {
            if (cam.modelType(t, i) != (t == AT::IR ? MT::LGM1F : MT::BS) || cam.stateVariables(t, i) != 1 ||
                cam.brownians(t, i) != 1)
                fail(4, "a model component is not LGM1F (rates) or Black-Scholes (FX, equities)");
            const std::size_t s = cam.pIdx(t, i);
            m.comp[s] = {t, i};
            m.brownian[s] = cam.wIdx(t, i);
            m.labels[s] = t == AT::IR   ? "IR:" + cam.irlgm1f(i)->currency().code()
                          : t == AT::FX ? "FX:" + cam.fxbs(i)->currency().code() + base
                                        : "EQ:" + cam.eqbs(i)->name();
        }
    if (cam.brownians() != m.n) fail(4, "the model's Brownians are not one per state");
    // Coupling: an FX state carries r_0 - r_(j+1), an equity state the short rate of its currency.
    m.coupling.assign(m.nIr, RV(m.n, R(0)));
    for (std::size_t j = 0; j < cam.components(AT::FX); ++j) {
        m.coupling[0][cam.pIdx(AT::FX, j)] += 1;
        m.coupling[j + 1][cam.pIdx(AT::FX, j)] -= 1;
    }
    for (std::size_t k = 0; k < cam.components(AT::EQ); ++k)
        m.coupling[cam.ccyIndex(cam.eqbs(k)->currency())][cam.pIdx(AT::EQ, k)] += 1;
    for (const auto& par : cam.parametrizations())
        for (std::size_t i = 0; i < par->numberOfParameters(); ++i)
            for (double t : par->parameterTimes(i))
                if (t > 0) m.breaks.push_back(t);
    std::sort(m.breaks.begin(), m.breaks.end());
    m.breaks.erase(std::unique(m.breaks.begin(), m.breaks.end()), m.breaks.end());
    // Rate components share an H group when their H functions are identical at every probe time.
    std::vector<double> probes = m.breaks;
    for (double t : {0.25, 0.5, 1.0, 2.0, 5.0, 10.0, 30.0}) probes.push_back(t);
    std::vector<std::vector<double>> hs;
    for (std::size_t i = 0; i < m.nIr; ++i) {
        std::vector<double> h;
        for (double t : probes) h.push_back(cam.irlgm1f(i)->H(t));
        auto at = std::find(hs.begin(), hs.end(), h);
        m.group.push_back(int(at - hs.begin()));
        if (at == hs.end()) hs.push_back(h);
    }
    m.process = cam.stateProcess();
    return m;
}

std::string header(const Model& m, const std::string& format) {
    std::ostringstream j;
    j << "{\"format\":\"ttprisk.ore-" << format << "\",\"formatVersion\":1,\"byteOrder\":\"little\","
      << "\"dtype\":\"float64\",\"packageSha256\":\"" << m.packageSha << "\",\"valuationDate\":\""
      << ore::data::to_string(m.asof) << "\",\"dayCounter\":\"" << m.dc.name() << "\",\"n\":" << m.n
      << ",\"states\":[";
    for (std::size_t s = 0; s < m.n; ++s) j << (s ? "," : "") << "\"" << m.labels[s] << "\"";
    j << "],\"stateOrder\":\"ORE\",\"rounding\":\"binary128 to nearest float64, once\"";
    return j.str();
}

struct Interval {
    int index;
    std::vector<Date> dates; // the lattice, from t_a to t_b
};

std::vector<Interval> lattice(const fs::path& dir, const Model& m) {
    const Tree t = readJson(dir / "lattice.json");
    if (dateAt(t, "valuationDate", "lattice.json") != m.asof)
        fail(3, "lattice.json is for another valuation date than the package");
    std::vector<Interval> out;
    for (const auto& item : child(t, "intervals", "lattice.json")) {
        const Tree& node = item.second;
        Interval iv{node.get<int>("interval", 0), {}};
        for (const auto& d : strings(node, "lattice", "lattice.json")) iv.dates.push_back(ore::data::parseDate(d));
        if (iv.dates.size() < 2 || iv.dates.front() != dateAt(node, "start", "lattice.json") ||
            iv.dates.back() != dateAt(node, "end", "lattice.json") || iv.dates.front() < m.asof ||
            std::adjacent_find(iv.dates.begin(), iv.dates.end(), std::greater_equal<Date>()) != iv.dates.end())
            fail(3, "lattice.json: interval " + std::to_string(iv.index) + " is not a lattice from start to end");
        out.push_back(iv);
    }
    if (out.empty()) fail(3, "lattice.json has no interval");
    return out;
}

std::string rowsJson(const std::vector<std::string>& rows) {
    std::string out;
    for (const auto& r : rows) out += (out.empty() ? "" : ",") + r;
    return "[" + out + "]";
}

// ---- moments ------------------------------------------------------------------------------------------------
int momentsMode(const fs::path& dir) {
    Model m = loadModel(dir);
    Writer w(dir / "moments.f64");
    std::vector<std::string> rows;
    for (const auto& iv : lattice(dir, m))
        for (std::size_t k = 0; k + 1 < iv.dates.size(); ++k)
            for (const std::string kind : {"step", "to_end"}) {
                const Date to = kind == "step" ? iv.dates[k + 1] : iv.dates.back();
                const double s = m.time(iv.dates[k]), u = m.time(to);
                const Moments mo = m.moments(s, u);
                const M nb = m.nullBasis(s, u, mo.S);
                rows.push_back("{\"interval\":" + std::to_string(iv.index) + ",\"latticeIndex\":" + std::to_string(k) +
                               ",\"kind\":\"" + kind + "\",\"from\":\"" + ore::data::to_string(iv.dates[k]) +
                               "\",\"to\":\"" + ore::data::to_string(to) + "\",\"offset\":" +
                               std::to_string(w.count * 8) + ",\"nullDim\":" + std::to_string(nb.c) + "}");
                put(w, mo.A.v, mo.c, mo.S.v, nb.v);
            }
    const std::string data = w.close();
    writeText(dir / "moments.json",
              header(m, "moments") + ",\"rowLayout\":[\"A n*n\",\"c n\",\"Sigma n*n\",\"null_basis n*nullDim\"],"
                                     "\"rows\":" + rowsJson(rows) + ",\"data\":" + data + "}\n");
    return 0;
}

// ---- bridge-factors -----------------------------------------------------------------------------------------
int bridgeFactorsMode(const fs::path& dir) {
    Model m = loadModel(dir);
    const std::size_t n = m.n;
    Writer wb(dir / "bridge_factors.f64");
    std::vector<std::string> bridge, grid;
    for (const auto& iv : lattice(dir, m)) {
        const double tb = m.time(iv.dates.back());
        for (std::size_t k = 1; k + 1 < iv.dates.size(); ++k) {
            const double s = m.time(iv.dates[k - 1]), u = m.time(iv.dates[k]);
            const std::string at = "interval " + std::to_string(iv.index) + " lattice " + std::to_string(k);
            const Moments one = m.moments(s, u), toEnd = m.moments(s, tb), rest = m.moments(u, tb);
            // Conditioning on X(t_b): Sigma(u_k-1, t_b) inverted on its support R_e only.
            const M inverse = supportFactor(toEnd.S, orth(m.span(s, tb)), at + " endpoint").second;
            const M gain = mul(mul(one.S, tr(rest.A)), inverse); // M_end
            const M mPrev = lin(one.A, -1, mul(gain, toEnd.A));
            std::vector<Q> m0 = one.c;
            for (std::size_t i = 0; i < n; ++i)
                for (std::size_t j = 0; j < n; ++j) m0[i] -= gain(i, j) * toEnd.c[j];
            M cond = lin(one.S, -1, mul(mul(gain, rest.A), one.S));
            cond = lin(cond, 1, tr(cond));
            for (Q& x : cond.v) x /= 2;
            // The residual support S_k = R_1 cap R_2 (exact), its factor L and its complement.
            Span nulls = m.span(s, u).perp();
            nulls.add(m.span(u, tb).perp());
            const M factor = supportFactor(cond, orth(nulls.perp()), at + " residual").first;
            bridge.push_back("{\"interval\":" + std::to_string(iv.index) + ",\"latticeIndex\":" + std::to_string(k) +
                             ",\"date\":\"" + ore::data::to_string(iv.dates[k]) + "\",\"rank\":" +
                             std::to_string(factor.c) + ",\"offset\":" + std::to_string(wb.count * 8) + "}");
            put(wb, mPrev.v, gain.v, m0, factor.v, orth(nulls).v);
        }
    }
    const std::string bridgeData = wb.close();
    const Tree g = readJson(dir / "grid.json");
    if (dateAt(g, "valuationDate", "grid.json") != m.asof)
        fail(3, "grid.json is for another valuation date than the package");
    Writer wg(dir / "grid_factors.f64");
    Date prev = m.asof;
    for (const auto& text : strings(g, "dates", "grid.json")) {
        const Date d = ore::data::parseDate(text);
        if (d <= prev) fail(3, "grid.json: the dates do not increase from the valuation date");
        const double s = m.time(prev), u = m.time(d);
        const Moments mo = m.moments(s, u);
        const std::string index = std::to_string(grid.size() + 1);
        m.nullBasis(s, u, mo.S);
        const M factor = supportFactor(mo.S, orth(m.span(s, u)), "grid interval " + index).first;
        grid.push_back("{\"interval\":" + index + ",\"from\":\"" + ore::data::to_string(prev) + "\",\"to\":\"" +
                       ore::data::to_string(d) + "\",\"rank\":" + std::to_string(factor.c) + ",\"offset\":" +
                       std::to_string(wg.count * 8) + "}");
        put(wg, mo.A.v, mo.c, factor.v);
        prev = d;
    }
    const std::string gridData = wg.close();
    writeText(dir / "factors.json",
              header(m, "bridge-factors") +
                  ",\"bridgeLayout\":[\"M_prev n*n\",\"M_end n*n\",\"m0 n\",\"L n*rank\",\"cond_null_basis n*(n-rank)\"],"
                  "\"bridge\":" + rowsJson(bridge) + ",\"gridLayout\":[\"A n*n\",\"c n\",\"G n*rank\"],\"grid\":" +
                  rowsJson(grid) + ",\"data\":[" + bridgeData + "," + gridData + "]}\n");
    return 0;
}

// ---- driver-loadings (F34) ----------------------------------------------------------------------------------
// Gauss-Legendre nodes and weights on [-1, 1] in binary128 (Newton on P_m).
std::vector<std::pair<Q, Q>> gaussLegendre(int order) {
    std::vector<std::pair<Q, Q>> out;
    const Q pi = boost::math::constants::pi<Q>();
    for (int i = 1; i <= order; ++i) {
        Q x = cos(pi * (Q(i) - Q(0.25)) / (Q(order) + Q(0.5))), dp = 0;
        for (int it = 0; it < 100; ++it) {
            Q p0 = 1, p1 = x;
            for (int k = 2; k <= order; ++k) {
                const Q pk = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k;
                p0 = p1;
                p1 = pk;
            }
            dp = order * (x * p1 - p0) / (x * x - 1);
            const Q dx = p1 / dp;
            x -= dx;
            if (abs(dx) <= std::numeric_limits<Q>::epsilon()) break;
        }
        out.emplace_back(x, 2 / ((1 - x * x) * dp * dp));
    }
    return out;
}

std::size_t driverState(const Model& m, const std::string& factor, const std::string& component) {
    const auto& cam = *m.cam;
    const std::string kind = factor.substr(0, factor.find(':')), name = factor.substr(factor.find(':') + 1);
    const std::string ccy = name.substr(0, name.find('|'));
    try {
        if (kind == "ir_curve" && component == "lgm_state")
            return cam.pIdx(AT::IR, cam.ccyIndex(ore::data::parseCurrency(ccy)));
        if (kind == "fx_spot" && component == "spot" && cam.ccyIndex(ore::data::parseCurrency(ccy)) > 0)
            return cam.pIdx(AT::FX, cam.ccyIndex(ore::data::parseCurrency(ccy)) - 1);
        if (kind == "equity_spot" && component == "spot") return cam.pIdx(AT::EQ, cam.eqIndex(name));
    } catch (const std::exception&) {
    }
    fail(3, "drivers.json: " + factor + " (" + component + ") is not a driver of the model");
}

int driverLoadingsMode(const fs::path& dir) {
    Model m = loadModel(dir);
    const std::size_t n = m.n;
    // The canonical drivers, one per Brownian: canonical driver a drives the state of[a].
    std::vector<std::size_t> of;
    std::string names;
    const Tree drivers = readJson(dir / "drivers.json");
    for (const auto& item : child(drivers, "drivers", "drivers.json")) {
        const std::string factor = item.second.get<std::string>("factor", "");
        of.push_back(driverState(m, factor, item.second.get<std::string>("component", "")));
        names += (names.empty() ? "\"" : ",\"") + factor + "\"";
    }
    std::vector<std::size_t> sorted = of;
    std::sort(sorted.begin(), sorted.end());
    if (of.size() != n || std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
        fail(3, "drivers.json does not name each of the model's drivers once");
    const std::size_t q = n;
    // The Cholesky factor of the driver correlation in canonical order (semi-definite: a zero pivot, a zero column).
    const QuantLib::Matrix& corr = m.cam->correlation();
    M chol(q, q);
    for (std::size_t j = 0; j < q; ++j)
        for (std::size_t i = j; i < q; ++i) {
            Q x = corr[m.brownian[of[i]]][m.brownian[of[j]]];
            for (std::size_t k = 0; k < j; ++k) x -= chol(i, k) * chol(j, k);
            if (i == j) chol(j, j) = x > 0 ? Q(sqrt(x)) : Q(0);
            else chol(i, j) = chol(j, j) > 0 ? Q(x / chol(j, j)) : Q(0);
        }
    const Tree days = readJson(dir / "days.json");
    std::vector<Date> dates;
    for (const auto& d : strings(days, "days", "days.json")) dates.push_back(ore::data::parseDate(d));
    if (dates.size() < 2 || dates.front() != m.asof || dateAt(days, "start", "days.json") != m.asof ||
        std::adjacent_find(dates.begin(), dates.end(), std::greater_equal<Date>()) != dates.end())
        fail(3, "days.json is not the start (the package's valuation date) and the days after it");
    const auto nodes = gaussLegendre(8);
    Writer w(dir / "driver_loadings.f64");
    std::vector<std::string> rows;
    for (std::size_t day = 1; day < dates.size(); ++day) {
        const double s0 = m.time(dates[day - 1]), s1 = m.time(dates[day]);
        const Moments mo = m.moments(s0, s1);
        const Q delta = Q(s1) - Q(s0);
        M b(n, q), e(n, q);
        std::vector<double> cuts{s0};
        for (double t : m.breaks)
            if (t > s0 && t < s1) cuts.push_back(t);
        cuts.push_back(s1);
        for (std::size_t piece = 0; piece + 1 < cuts.size(); ++piece) { // quadrature per parameter piece
            const Q a = cuts[piece], h = (Q(cuts[piece + 1]) - a) / 2;
            for (const auto& [x, weight] : nodes) {
                const Q s = a + h * (x + 1);
                const M phi = m.moments(s.convert_to<double>(), s1, false).A; // A(s, d)
                M loading(n, q); // D(s) on the canonical drivers times the Cholesky factor
                for (std::size_t d = 0; d < q; ++d)
                    for (std::size_t j = 0; j < q; ++j)
                        loading(of[d], j) = Q(m.vol(of[d], s.convert_to<double>())) * chol(d, j);
                const M term = mul(phi, loading);
                b = lin(b, weight * h / sqrt(delta), term);
                e = lin(e, weight * h * sqrt(Q(3)) * (2 * (s - s0) / delta - 1) / sqrt(delta), term);
            }
        }
        const M residual = lin(lin(mo.S, -1, mul(b, tr(b))), -1, mul(e, tr(e)));
        Q num = 0, den = 0;
        for (std::size_t i = 0; i < n * n; ++i) {
            num += residual.v[i] * residual.v[i];
            den += mo.S.v[i] * mo.S.v[i];
        }
        const double remainder = den > 0 ? Q(sqrt(num / den)).convert_to<double>() : 0.0;
        rows.push_back("{\"date\":\"" + ore::data::to_string(dates[day]) + "\",\"offset\":" +
                       std::to_string(w.count * 8) + ",\"residualRemainder\":" + roundTrip(remainder) + "}");
        put(w, mo.A.v, mo.c, b.v, e.v);
        w.put(remainder);
    }
    const std::string data = w.close();
    writeText(dir / "loadings.json",
              header(m, "driver-loadings") + ",\"q\":" + std::to_string(q) + ",\"drivers\":[" + names +
                  "],\"quadrature\":\"Gauss-Legendre, 8 nodes per parameter piece\",\"rowLayout\":[\"A n*n\","
                  "\"c n\",\"B n*q\",\"E n*q\",\"residual_remainder 1\"],\"rows\":" + rowsJson(rows) +
                  ",\"data\":" + data + "}\n");
    return 0;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: ttprisk-ore-tools state-dump|moments|bridge-factors|driver-loadings <dir>\n";
        return 2;
    }
    const std::string mode = argv[1];
    const fs::path dir = argv[2];
    try {
        if (mode == "state-dump") return stateDump(dir);
        if (mode == "moments") return momentsMode(dir);
        if (mode == "bridge-factors") return bridgeFactorsMode(dir);
        if (mode == "driver-loadings") return driverLoadingsMode(dir);
        std::cerr << "ttprisk-ore-tools: unknown mode " << mode << "\n";
        return 2;
    } catch (const ToolError& e) {
        std::cerr << "ttprisk-ore-tools " << mode << ": " << e.message << "\n";
        return e.code;
    } catch (const std::exception& e) {
        std::cerr << "ttprisk-ore-tools " << mode << ": " << e.what() << "\n";
        return 3;
    }
}
