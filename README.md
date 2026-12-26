# MUKADE · The Devourer of Gods

Uma centopeia envolve uma estátua de Buda e contorna a lua vermelha. Aos pés da escadaria, um viajante segura uma lanterna.

![Animação de Mukade em ASCII](preview.gif)

Animação em Java 2D e Swing com um ciclo de 20 segundos e três modos de renderização.

## Executar

Basta ter o JDK 17 ou superior e o arquivo `Mukade.java`. Na pasta do código, execute no terminal

```powershell
java Mukade.java
```

O mapa de cores da cena está incorporado ao código. O Java usa a fonte monoespaçada disponível no sistema, por isso o desenho das letras pode variar entre computadores. O GIF serve apenas para visualizar a animação no GitHub.

## Controles

| Tecla | Ação |
| --- | --- |
| 1 / 2 / 3 | ASCII, pontilhismo ou grãos de areia |
| Espaço | Pausar ou continuar |
| F11 | Alternar tela cheia |
| H | Exibir atalhos |
| P / T | Salvar o quadro em PNG ou texto ASCII |
| M / G | Exportar o ciclo completo em MP4 ou GIF |
| Esc | Sair da tela cheia ou fechar |

## Como funciona

A grade de 320 × 120 células determina a cor e a intensidade de cada caractere. Duas curvas de Catmull–Rom descrevem as partes visíveis da centopeia. A cinemática inversa posiciona as articulações das patas, e a diferença de fase entre elas cria a sequência dos passos. As antenas seguem curvas de Bézier independentes.

## Exportação

Os atalhos salvam os arquivos em `exports/`. Para gerar vídeos ou GIFs, instale o FFmpeg no PATH. A exportação em MP4 usa libx264. A reprodução e as exportações em PNG e TXT funcionam apenas com o JDK.

```powershell
java Mukade.java --png exports/mukade.png 0 0
java Mukade.java --txt exports/mukade.txt 0 0
java Mukade.java --mp4 exports/mukade.mp4 0 20
java Mukade.java --gif exports/mukade.gif 0 20
```

No terminal, use `0` para ASCII, `1` para pontilhismo ou `2` para grãos de areia. O último número define o instante do quadro ou a duração do ciclo em segundos. A saída TXT sempre usa ASCII.

| Formato | Resolução | Reprodução |
| --- | --- | --- |
| MP4 | 1920 × 1080 | 30 fps |
| GIF | 768 × 432 | 10 fps |
| PNG | 1920 × 1080 | Quadro único |
| TXT | 320 × 120 | Caracteres sem cor |

Para testar a continuidade do ciclo nos três modos, execute `java Mukade.java --check`.
