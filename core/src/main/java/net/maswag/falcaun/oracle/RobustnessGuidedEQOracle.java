package net.maswag.falcaun.oracle;

/**
 * Equivalence oracle searching for a counterexample guided by the robustness values of a {@link RobustnessOracle}.
 */
public interface RobustnessGuidedEQOracle extends EvaluationCountable.MealyEquivalenceOracle<String, String> {
    /**
     * Sets how the length of the test words is interpreted if the admissible language is restricted. The default is
     * {@link LengthMode#BOUNDED}.
     */
    void setLengthMode(LengthMode lengthMode);
}
