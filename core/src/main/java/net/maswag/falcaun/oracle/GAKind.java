package net.maswag.falcaun.oracle;

/**
 * The genetic algorithm used by {@link GAEQOracle}.
 */
public enum GAKind {
    /**
     * jMetal's steady-state GA: one offspring is evaluated in each iteration. If the SUL is executed in parallel,
     * only the initial population is evaluated in parallel. This is the default.
     */
    STEADY_STATE,
    /**
     * jMetal's generational GA: the offspring population is evaluated in each iteration, in parallel if the SUL is
     * executed in parallel. The population size must be even.
     */
    GENERATIONAL
}
