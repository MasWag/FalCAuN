package net.maswag.falcaun;

import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.CyclicBarrier;

import static org.junit.jupiter.api.Assertions.*;

class TimeMeasureTest {
    @Test
    void singleThread() throws InterruptedException {
        TimeMeasure measure = new TimeMeasure();
        assertThrows(RuntimeException.class, measure::stop);
        measure.start();
        assertThrows(RuntimeException.class, measure::start);
        Thread.sleep(20);
        measure.stop();
        assertTrue(measure.getSecond() >= 0.02, "measured " + measure.getSecond());
        measure.reset();
        assertEquals(0.0, measure.getSecond());
        // reset also cancels the measurement of the current thread
        measure.start();
        measure.reset();
        assertThrows(RuntimeException.class, measure::stop);
    }

    @Test
    void concurrentMeasurementsAreSummed() throws Exception {
        TimeMeasure measure = new TimeMeasure();
        final int threads = 4;
        CyclicBarrier barrier = new CyclicBarrier(threads);
        List<Thread> workers = new ArrayList<>();
        List<Throwable> errors = new ArrayList<>();
        for (int i = 0; i < threads; i++) {
            Thread worker = new Thread(() -> {
                try {
                    barrier.await();
                    measure.start();
                    Thread.sleep(100);
                    measure.stop();
                } catch (Throwable e) {
                    synchronized (errors) {
                        errors.add(e);
                    }
                }
            });
            workers.add(worker);
            worker.start();
        }
        for (Thread worker : workers) {
            worker.join();
        }
        assertTrue(errors.isEmpty(), errors.toString());
        // The overlapping measurements of the threads are summed
        assertTrue(measure.getSecond() >= threads * 0.1, "measured " + measure.getSecond());
    }
}
