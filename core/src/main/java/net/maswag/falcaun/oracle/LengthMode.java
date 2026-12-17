package net.maswag.falcaun.oracle;

/**
 * How the equivalence oracles guided by the robustness interpret the length of the input words if the
 * {@link AdmissibleLanguage} is restricted. Without a restriction, both of them generate the words of the given length.
 */
public enum LengthMode {
    /**
     * The length is an upper bound. A word is shorter only if it has no admissible continuation.
     */
    BOUNDED,
    /**
     * Only the words of exactly the given length are generated. No word is generated if there is no such word.
     * <p>
     * An input is chosen only if the remaining inputs can be completed. For a language not given by a DFA, deciding
     * this may require the enabled inputs of exponentially many words in the length.
     */
    EXACT
}
