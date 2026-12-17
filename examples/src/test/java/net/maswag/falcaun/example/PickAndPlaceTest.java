package net.maswag.falcaun.example;

import net.maswag.falcaun.verification.VerificationResult;
import org.junit.jupiter.api.Test;

import java.util.List;

import static org.junit.jupiter.api.Assertions.*;

class PickAndPlaceTest {
    @Test
    void falsifiedByAvailableInstructions() throws Exception {
        // The robot throws an exception for the instructions not available, which aborts the verification
        VerificationResult<List<Double>> result = PickAndPlace.verify();
        assertTrue(result.failure().isEmpty());
        assertTrue(result.allTargetsFalsified());
        VerificationResult.Counterexample<List<Double>> cex = result.confirmedCounterexamples().get(0);
        assertTrue(PickAndPlace.availableInstructions().accepts(cex.abstractInput()), cex.abstractInput().toString());
        assertTrue(cex.abstractInput().length() >= 7);
        assertEquals("2", cex.sutOutput().lastSymbol());
    }
}
