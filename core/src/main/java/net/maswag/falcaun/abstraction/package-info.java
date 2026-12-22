/**
 * Mappings between the concrete signals and the finite abstract alphabets used in automata learning.
 *
 * <p>{@link net.maswag.falcaun.abstraction.SignalDiscretizer} is the interface of such mappings. Its main
 * implementations are {@link net.maswag.falcaun.abstraction.NumericSULMapper},
 * {@link net.maswag.falcaun.abstraction.SignalAdapter}, and the specification-guided
 * {@link net.maswag.falcaun.abstraction.NumericSULMapperWithSGA}. An {@link net.maswag.falcaun.abstraction.InputMapper}
 * maps each input letter to a numerical vector. Compose instances of
 * {@link net.maswag.falcaun.abstraction.ScalarInputMapper} with
 * {@link net.maswag.falcaun.abstraction.ProductInputMapper} for multiple input signals.
 * An {@link net.maswag.falcaun.abstraction.OutputMapper} defines output thresholds.
 * Read these mappings from files with {@link net.maswag.falcaun.abstraction.InputMapperReader} and
 * {@link net.maswag.falcaun.abstraction.OutputMapperReader}.</p>
 */
package net.maswag.falcaun.abstraction;
