package net.maswag.falcaun.abstraction;

import java.io.IOException;
import java.util.Objects;

/** Reads numerical input mappers with one whitespace-separated scalar alphabet per line. */
public final class InputMapperReader extends AbstractMapperReader {
    private InputMapperReader() {}

    /** Reads a product of scalars, skipping inf placeholders without assigning them letters. */
    public static InputMapper parse(String filename) throws IOException {
        return new ProductInputMapper(rawParse(filename).stream()
                .map(row -> new ScalarInputMapper(row.stream().filter(Objects::nonNull)
                        .mapToDouble(Double::doubleValue).toArray()))
                .toList());
    }
}
