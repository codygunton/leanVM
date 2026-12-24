module

public import ProverX64V3Clmul.Execute.SegRun.Top.Bridge
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Table

/-!
# The merge's first half in `segments::run` (x86-64): an edge between two `sc` templates

`sc_next` is `At2.next_out` for the first half's templates (`Serial.sc`, `Bridge`'s ghosts
`BaseG`): the leaf's checks (`edgeOk2`, the base regions' cover `covered`, the written windows'
`limOut`) are decided in the walks' modules; the bounds of the spills come from `Bridge.spill_ok`;
a write to a window (a region from `13`, not read-only) is outer memory (`sc_out`). What is left
to the step is the target's new regions (`Fresh2`), its aliases and own bounds, and its facts.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- The ranges of `lim` in the windows (from region `13`) lie in a region of `A` that is not
read-only. -/
def limOut (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ decide (q.1 < 13) || (!A.ro.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

end

public section

variable [Host] {c : Ctx} {it : BitVec 64}

omit [Host] in
/-- A byte of `lim` is in its base ranges (`baseLim`) or in one of its windows' ranges. -/
theorem inLim_split {env : Env} {lim : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : InLim env lim a) :
    InLim env (baseLim lim) a ∨ ∃ q ∈ lim, 13 ≤ q.1 ∧ ∃ b sz, env.regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  by_cases h13 : q.1 < 13
  · exact .inl ⟨q, List.mem_filter.mpr ⟨hq, by simpa using h13⟩, b, sz, hb, h1, h2⟩
  · exact .inr ⟨q, hq, by omega, b, sz, hb, h1, h2⟩

/-- **A byte of a window is outer memory**: region `r ≥ 13` of an `sc` template, not read-only,
is apart from the writable base regions. -/
theorem sc_out {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {A : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) H A P g st) (hg : BaseG c it g)
    (hC : A = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    {r : Nat} (hr : 13 ≤ r) (hro : r ∉ A.ro) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt c.k g st.data).regions[r]? = some (b, n)) {a : BitVec 64}
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) : Out c a := by
  rintro ⟨w, hw, hin⟩
  obtain ⟨i', hi, hbi⟩ := wIdx_of_wrs hw
  have hi13 := wIdx_lt i' hi
  have hbi' : (A.envAt c.k g st.data).regions[i']? = some w := by
    show (A.regions g)[i']? = _
    subst hC
    rw [hg.region_base hi13]
    exact hbi
  have hap := hA.wf.disjointOf r i' b w.1 n w.2 hro (by omega) hb hbi'
  have hnw := hA.wf.noWrap i' _ _ hbi'
  rw [inRange_iff hnw] at hin
  clear hnw
  omega

/-- **The cover of an edge's writes**: the source's dirty ranges and the leaf's base ranges are the
target's dirty ranges (`covered`), its windows' ranges outer memory. -/
theorem sc_cov {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d' : MachineData}
    {A B : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st) (hg : BaseG c it g)
    (hC : A = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hv : GOk σ [] (A.envAt c.k g st.data) g')
    (hcv : (A.dirty ++ baseLim lim).all (covered σ [] A B) = true) (hlo : limOut A lim = true) :
    ∀ a, InLim (A.envAt c.k g st.data) (A.dirty ++ lim) a ∨ NoH g a →
      InLim (B.envAt c.k g' d') B.dirty a ∨ NoH g' a ∨ Out c a := by
  intro a ha
  rcases ha with ha | ha
  · rw [inLim_append] at ha
    rcases ha with ha | ha
    · exact .inl (covered_all hv hcv (inLim_append.mpr (.inl ha)))
    · rcases inLim_split ha with ha | ⟨q, hq, h13, b, sz, hb, h1, h2⟩
      · exact .inl (covered_all hv hcv (inLim_append.mpr (.inr ha)))
      · have hq' := List.all_eq_true.mp hlo q hq
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hq'
        rcases hq' with hq' | ⟨hro, hsz⟩
        · omega
        have hsz' : sizeAt A.toCut q.1 = sz := sizeAt_of hb
        refine .inr (.inr (sc_out hA hg hC h13 hro hb (by omega) (by omega)))
  · exact ha.elim

/-- **An edge between two `sc` templates** to a cut `B` with no new region: the leaf's checks
(`edgeOk2`, `covered` over the base ranges, `limOut`), `σ` binding no shared ghost, `B`'s aliases
and own bounds, and its facts. -/
theorem sc_next {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState}
    {A B : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)} {dty : List (Nat × Nat × Nat)}
    {i' : Nat} {regs' : List (Reg64 × Sym)} {words' : List Write} {rs' : List (Nat × Nat)}
    {al' : List (Sym × Nat × Int)} {ro' born' : List Nat} {vregs' : List (RegMm × List Sym)}
    {ret' : Nat} {labs' : List (Label × Nat)} {bnds' : List (Sym × Nat)}
    {dty' : List (Nat × Nat × Nat)}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st) (hg : BaseG c it g) (hL : Layout c)
    (hC : A = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    (hCB : B = Serial.sc i' regs' words' rs' al' ro' born' vregs' ret' labs' bnds' dty')
    (hm : Match (A.envAt c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (c.k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true) (hσ : ∀ q ∈ σ, 45 ≤ q.1) (hp : B.rs.length ≤ p)
    (hcv : (A.dirty ++ baseLim lim).all (covered σ [] A B) = true) (hlo : limOut A lim = true)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bnds',
      (q.1.eval (B.envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt c.k g st.data)) st'.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' (gOf σ (A.envAt c.k g st.data)) st' := by
  have hg' : BaseG c it (gOf σ (A.envAt c.k g st.data)) := hg.of_gOf hσ fun _ ↦ rfl
  refine hA.next_out hm hpc hok (fresh2_none hp) hal (fun q hq ↦ ?_)
    (sc_cov hA hg hC (fun _ _ ↦ rfl) hcv hlo) hP
  subst hCB
  rcases List.mem_append.mp hq with hq | hq
  · have hr : ∀ r, r < 13 → ((Serial.sc i' regs' words' rs' al' ro' born' vregs' ret' labs'
        bnds' dty').envAt c.k (gOf σ (A.envAt c.k g st.data)) st'.data).regions[r]? =
        (baseRegions c)[r]? := fun r hr ↦
      hg'.region_base (i := i') (regs := regs') (words := words') (rs := rs') (al := al') (ro := ro')
        (born := born') (vregs := vregs') (ret := ret') (labs := labs') (bnds := bnds')
        (dty := dty') hr
    exact spill_ok hg' hL (by rw [hr 0 (by decide)]; rfl) (by rw [hr 10 (by decide)]; rfl)
      (by rw [hr 11 (by decide)]; rfl) q hq
  · exact hbd q hq

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
