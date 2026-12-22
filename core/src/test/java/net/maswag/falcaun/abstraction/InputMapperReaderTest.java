package net.maswag.falcaun.abstraction;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import static org.junit.jupiter.api.Assertions.*;

class InputMapperReaderTest {
    @Test
    void parse() throws IOException {
        InputMapper mapper = InputMapperReader.parse("../example/shell/AT.imap.tsv");
        assertEquals(2, mapper.getDimension());
        assertEquals(List.of(0.0, 0.0), mapper.mapInput("aa"));
        assertEquals(List.of(100.0, 325.0), mapper.mapInput("bb"));
        assertEquals(4, mapper.constructAbstractAlphabet().size());
    }

    @Test
    void placeholdersAndEmptyFiles(@TempDir Path directory) throws IOException {
        Path file = directory.resolve("input.tsv");
        Files.writeString(file, "2.5\tinf  -1.0\n");
        assertEquals(List.of(-1.0), InputMapperReader.parse(file.toString()).mapInput("b"));
        Files.writeString(file, "");
        assertTrue(InputMapperReader.parse(file.toString()).constructAbstractAlphabet().isEmpty());
        Files.writeString(file, "inf\n");
        assertThrows(IllegalArgumentException.class, () -> InputMapperReader.parse(file.toString()));
    }
}
