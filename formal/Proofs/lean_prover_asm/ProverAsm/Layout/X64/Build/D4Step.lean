module

public import ProverAsm.Layout.X64.Build.D4Loop
public import ProverAsm.Layout.X64.Build.D4Defs

/-!
# The small fill's edges

`edgeSmall4`: an edge of the small fill that writes only the frame and `IN_TASK` reaches its target with S3's facts, S4's
buffers and `KeepD4` (`edgeGen_at`, `keepD4_walk`), its own ghosts from 231 on. The facts at the small fill's cuts:
`P4K` (S4's buffers holding `b`, `KeepD4`, `Win5`, a memory below a block of cells), at `cP4` (`PP4`: the pages'
buffer at ghost 231) and at the loop's head `cL4` (`PL4`: the buffers after `i` cells, `memBuf4`, the first page at
ghost 232, `PageAt`). `toC6`: the edge to S5's start after the last cell, to `P6`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Bufs Win gPowers fillMemorySmall block)

set_option Elab.async false

@[expose] public section

/-- The buffers after the six tables' fills. -/
def b6 (M : Model4) : Bufs := fillsTo M.b M.wins M.fill 6

/-- **The buffers after the small fill's first `i` cells.** -/
def memBuf4 (M : Model4) (a : BuildArgs) (i : Nat) : Bufs := memPre (b6 M) M.wins (gPowers a.run.span) a.run.mem i

/-- The memory's first page's address, `0` when it has none. -/
def PageAt (a : BuildArgs) (v : BitVec 64) : Prop :=
  (a.mem.pages.size = 0 ∧ v = 0) ∨ (0 < a.mem.pages.size ∧ v = a.pages 0)

theorem memBuf4_zero (M : Model4) (a : BuildArgs) : memBuf4 M a 0 = b6 M := memPre_zero _ _ _ _

/-- **The small fill's buffers at the memory's length are `build`'s memory image** (below a block of cells). -/
theorem memBuf4_len {M : Model4} {a : BuildArgs} (hlen : a.mem.len < 1024) (chunk : Nat) :
    memBuf4 M a a.mem.len = memFillB chunk (fillsTo M.b M.wins M.fill 6) M.wins a := by
  unfold memFillB
  simp only [show a.run.mem.len < block from hlen, ↓reduceIte]
  exact memPre_len _ _ _ _

section
variable [Host]

/-- **D4's facts at the small fill's cuts**: S3's facts, S4's buffers holding `b`, `KeepD4`, the memory's four windows
and a memory below a block of cells. -/
def P4K (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (b : Bufs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M b g d ∧ KeepD4 a M m0 g d ∧ Win5 a M g ∧ a.mem.len < 1024

/-- **The facts at `cP4`**: `P4K` before any cell, the pages' buffer at ghost 231, at least one page. -/
def PP4 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P4K R₂ σs T sc pool wp k tb m0 M a (b6 M) g d ∧ g 231 = a.pagesBuf ∧ 0 < a.mem.pages.size

/-- **The facts at the loop's head `cL4`**: `P4K` after the first `i` cells (ghost 233), `i` below the memory's
length, the first page at ghost 232. -/
def PL4 (R₂ : RtState → MachineData → Prop) (σs : RtState) (T : Nat) (sc : Scratches) (pool wp : BitVec 64)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4) (a : BuildArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  P4K R₂ σs T sc pool wp k tb m0 M a (memBuf4 M a (g 233).toNat) g d ∧ (g 233).toNat < a.mem.len ∧ PageAt a (g 232)

end

/-- `Win5` reads only ghosts 227 to 230. -/
theorem Win5.congr {a : BuildArgs} {M : Model4} {g g' : Nat → BitVec 64}
    (he : ∀ c < 4, g' (227 + c) = g (227 + c)) (h : Win5 a M g) : Win5 a M g' := fun c hc => by
  rw [he c hc]
  exact h c hc

/-- Each of `alt4`'s ways keeps the windows' addresses. -/
theorem alt4_wins {i j : Nat} {p : List (SBool × Bool) × List (Nat × Sym)} (hp : p ∈ alt4 i j) :
    ∀ q ∈ gWins, q ∈ p.2 := by
  intro q hq
  unfold alt4 at hp
  simp only [gWins, List.mem_cons, List.not_mem_nil, or_false] at hq
  split at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> simp [gWins]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **An edge's windows' addresses** are the source's when it takes one of `alt4`'s ways. -/
theorem wins_of_way {A B : Cut2} {S' : SState} {i j : Nat} {p : List (SBool × Bool) × List (Nat × Sym)}
    (hp : p ∈ alt4 i j) (hg : ∀ q ∈ p.2, sv (σE A B S') q.1 = q.2) (env : Env) :
    ∀ c < 4, gOf (σE A B S') env (227 + c) = env.vars (227 + c) := fun c hc => by
  have hq : (227 + c, Sym.var (227 + c)) ∈ gWins := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> simp [gWins]
  exact gOf_of_sv (hg _ (alt4_wins hp _ hq)) env

/-- **An edge of the small fill that writes only `lim4`**, from a cut with S3's regions first to `B` with them, its
own ghosts from 231 on and no wake loop's: `B` with S3's facts, S4's buffers and `KeepD4` at the edge's ghosts
(`P'` of them), given `B`'s new regions (`Fresh2`) and own aliases. -/
theorem edgeSmall4 [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {R₂ : RtState → MachineData → Prop}
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 (tkB a) R₂) {M : Model4}
    {A B : Cut2} {exA exB : List (Nat × Nat)} {alA alB : List (Sym × Nat × Int)} {rexA : List Nat}
    (hAr : A.rs = rs3 ++ exA) (hAa : A.aliases = c3.aliases ++ alA) (hAl : A.labels = labs1)
    (hAo : A.ro = c3.ro ++ rexA) (hrex : ∀ r ∈ rexA, rs3.length ≤ r)
    (hBr : B.rs = rs3 ++ exB) (hBa : B.aliases = c3.aliases ++ alB) (hBb : B.bounds = boundsD)
    (hBx : ∀ q ∈ exB, 231 ≤ q.1) (hwake : σWake A B = [])
    {b : Bufs} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (fun g d => P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M b g d ∧ KeepD4 a M m0 g d) g st)
    {S' : SState} (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeGen A B S' = true) (hw : writesWithin S' lim4 = true)
    (hfr : Fresh2 m0 st1.data (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) B
      (gOf (σE A B S') (A.envAt k g st.data)) (pGen B))
    (halB : ∀ q ∈ alB, q.1.eval (B.envAt k (gOf (σE A B S') (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf (σE A B S') (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : P4B R₂ (fun _ _ _ => True) σs T sc pool wp k tb m0 M b (gOf (σE A B S') (A.envAt k g st.data))
        st1.data → KeepD4 a M m0 (gOf (σE A B S') (A.envAt k g st.data)) st1.data →
      P' (gOf (σE A B S') (A.envAt k g st.data)) st1.data) :
    At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) B P'
      (gOf (σE A B S') (A.envAt k g st.data)) st1 := by
  have hσ := σE_ge231 hBr hBx hwake S'
  have he : ∀ j < 231, gOf (σE A B S') (A.envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
  obtain ⟨hP, -⟩ := hA.p
  have h87 : g 87 = addrOf ".LCPI325_0" := hP.1.2.2.2.2
  have h165 : g 165 = addrOf ".LCPI325_1" := hP.2
  have hk := keepD4_walk h hS8 hRO hA hAr hAl hAo hrex hm hw (fun j hj => he j (by omega)) (he 214 (by omega))
  exact edgeGen_at h hA hAr hAa hBr hBa hBb (fun q hq => Nat.le_trans (by decide) (hBx q hq)) hm hpc hok h87 h165
    hfr halB (hP' hk.1 hk.2)

end

end

end ProverAsm.Layout.X64.Build
