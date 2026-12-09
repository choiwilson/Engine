add_executable(ore ore.cpp)
target_link_libraries(ore PUBLIC ${OREA_LIB_NAME} Boost::program_options)
msvc_wpo_options(ore Release RelWithDebInfo)

install(TARGETS ore
    RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR}
)

# ttprisk: the fork's companion program ttprisk-ore-tools (App/ttprisk_tools.cpp); it links ORE's libraries
# and changes none of them (fork policy, X15; the engine's Epic 8 story 8.1).
add_executable(ttprisk-ore-tools ttprisk_tools.cpp)
target_link_libraries(ttprisk-ore-tools PUBLIC ${OREA_LIB_NAME})
install(TARGETS ttprisk-ore-tools RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})
