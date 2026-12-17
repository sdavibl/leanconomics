# leanconomics
Apenas um repositório de testes para tentar achar alguma descoberta em Economia para Lean

## Carroll (2015), *Robustness and Linear Contracts* (branch `carroll-2015`)

Formalização do Teorema 2.3, primeira parte, de Carroll (2015), *American Economic Review*
105(2), 536–563, na versão com espaço de resultados finito. A numeração segue a versão de
trabalho de dezembro de 2012 (Seção 2 e Apêndice A). O enunciado é: existe um contrato linear
`w(y) = α y` que maximiza a garantia *maxmin* do principal entre todos os contratos com
responsabilidade limitada.

- O modelo segue a Seção 2.2. `Y` é finito, com `min Y = 0`. Uma ação é um par `(F, c)` com
  `F ∈ Δ(Y)` e `c ≥ 0`. As tecnologias são compactas e contêm o conjunto finito e não vazio
  `A₀` das ações conhecidas. O agente desempata a favor do principal.
- A etapa principal segue a prova alternativa do Apêndice A, que não usa separação de
  hiperplanos. A separação do texto principal só é necessária para a segunda parte do
  teorema (unicidade sob suporte completo), que ainda não foi formalizada.
- A hipótese de não trivialidade não é usada na existência do contrato ótimo. Ela só garante
  que a garantia ótima é positiva (`optimal_guarantee_pos`).
- O projeto depende do Mathlib `v4.31.0`, trazido por transitividade de
  [`formal-economics`](https://github.com/formal-economics/formal-economics), clonado como
  pasta irmã (`../formal-economics`). Nada nele é usado além do Mathlib.
- O registro cronológico está em [PROGRESSO.md](PROGRESSO.md).

### Estrutura

| Arquivo | Conteúdo |
|---|---|
| `lean-toolchain` | `leanprover/lean4:v4.31.0` |
| `lakefile.toml` | pacote `leanconomics`, biblioteca `CarrollProofs`, requer `FormalEconomics` em `../formal-economics` |
| `CarrollProofs.lean` | raiz da biblioteca |
| `CarrollProofs/Model.lean` | ações, tecnologias, contratos, `V_P(w|A)` com desempate a favor do principal, garantia `V_P`, esperanças e misturas |
| `CarrollProofs/Choice.lean` | o agente tem ação ótima em tecnologia compacta; cotas para `V_P` via `A₀` e `A₀ ∪ {a}` |
| `CarrollProofs/Compare.lean` | Apêndice A: todo contrato é superado (fracamente) por um contrato linear (`exists_linear_ge`) |
| `CarrollProofs/Linear.lean` | cota inferior (2.1), contrato zero e cota superior `V_P(α y) ≤ M`, com `M` o máximo de (2.11) sobre `A₀` |
| `CarrollProofs/Theorem.lean` | Teorema 2.3, primeira parte (`exists_optimal_linear`, `optimal_guarantee_pos`) |
| `CarrollProofs/Example.lean` | exemplo `Y = {0, 1}`, `A₀ = {(δ₁, 1/4)}`: participação ótima `1/2`, garantia `1/4` |
| `CarrollProofs/Checks.lean` | `#print axioms` dos resultados; fora da biblioteca |

### Como verificar

```
lake build
lake env lean CarrollProofs/Checks.lean
```

Todos os resultados listados em `Checks.lean` dependem só de `propext`, `Classical.choice` e
`Quot.sound`. Não há `sorry`.
