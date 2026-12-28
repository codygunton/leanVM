module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Kit
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Leaf

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: a call into the runtime

`RowKit.callRt` for a cut with regions beside the base ones and memory results: `callRtM`, from a
call leaf (`callChk`), the callee's contract, what it changed (outer memory, unmapped at the
entry, off the cut's regions from `3` on, or its ranges `clim`), to the cut after it or a stop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

open RC

omit [Host] in
/-- `gC` keeps the ghosts `σ` and the results do not name. -/
theorem gC_keepM [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {env : Env} {d2 : MachineData} {j : Nat}
    (hσ : σ.lookup j = none) (hres : (exOf res resM).contains j = false) :
    gC σ res resM env d2 j = env.vars j := by
  rw [gC_gok σ res resM env d2 j hres]
  simp [sv, hσ, Sym.eval]

/-- **The ghosts after a call** whose `σ` and results keep `Gh`'s. -/
theorem gh_gCM {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    (hσ : [17, 20, 27, 33].all (fun j ↦ σ.lookup j == none && !(exOf res resM).contains j) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d d2 : MachineData} (hg : r.Gh g) :
    r.Gh (gC σ res resM (A.envAt k g d) d2) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hσ
  obtain ⟨⟨h17, h17'⟩, ⟨h20, h20'⟩, ⟨h27, h27'⟩, ⟨h33, h33'⟩⟩ := hσ
  exact ⟨(gC_keepM h17 h17').trans hg.base, (gC_keepM h20 h20').trans hg.sa,
    (gC_keepM h27 h27').trans hg.got, (gC_keepM h33 h33').trans hg.pc⟩

/-- **A call into the runtime** from a cut `A` (the base regions and `more`), the leaf `S` checked
by `callChk`: what the callee changed is its ranges `clim`, or the callees' outer memory or
unmapped at the entry, in none of `A`'s regions from `3` on; at `B` with the facts `Q'`, or a stop
entry. -/
theorem callRtM (P : r.Loc) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {pre : List (Reg64 × Sym)} {pw : List Write}
    (hck : callChk σ res resM A B p S lim clim pre pw = true)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ρ.SpecStop (Kraken.label! l) Pc Qc) (hPc : Pc st1.data)
    (hchg : ∀ m2 : MachineData, Qc st1.data m2 → m2.df = false ∧
      ((∀ r, calleeSaved r = true → m2.regs.get64 r = st1.data.regs.get64 r) ∧ Kept st1.data.dmem m2.dmem) ∧
      ∀ a, m2.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim (A.envAt k g st.data) clim a ∨ ((r.O a ∨ Unm r.m a) ∧
          ∀ j b n, 3 ≤ j → (A.envAt k g st.data).regions[j]? = some (b, n) →
            ∀ i' < n, b + BitVec.ofNat 64 i' ≠ a))
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      Fresh2 r.m st2.data r.O B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually ρ.tr (fun st2 ↦
      r.At k B Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ ρ.Stp st2) st1 := by
  simp only [callChk, Bool.and_eq_true, List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, -⟩, -⟩, hcov⟩, hborn⟩, hσ⟩, hbd⟩, -⟩ := hck
  obtain ⟨hg, -, -⟩ := hA.p
  set E := A.envAt k g st.data with hE
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  refine Eventually.bindR (At2.callSR hA (Stp := ρ.Stp) (B := B) (σ := σ) (res := res) (resM := resM)
    (p := p) (cp := []) (H' := r.OutU) (P' := r.PF Q') (Rc := Rc r E) hm hpc hspec hPc hi hok ?_)
    fun st2 h ↦ .done _ h
  intro st2 hq
  obtain ⟨hdf2, hsv, hch⟩ := hchg st2.data hq
  obtain ⟨hfr, hal, hQ⟩ := hB st2 hq
  have hv := gC_gok σ res resM E st2.data
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ h.1, fun j b n hb i' hi' h ↦ h.2 j b n hb i' hi' rfl,
    hsv.2, hsv.1⟩, ?_, hfr, hal, ?_, fun a ha ↦ ?_, gh_gCM hσ hg, hdf2, hQ⟩
  · -- what the callee changed
    by_contra hne
    rcases hch a hne with hc | ⟨hO, hhi⟩
    · exact ha (.inl hc)
    · refine ha (.inr (.inl ⟨hO, fun j b n hb i' hi' he ↦ ?_⟩))
      rcases Nat.lt_or_ge j 3 with hj | hj
      · obtain ⟨n1, n2⟩ := RC.low_regions P hrs hg hj hb i' hi'
        rw [he] at n1 n2
        exact hO.elim n1 n2
      · exact hhi j b n hj hb i' hi' he
  · intro c hc; cases hc
  · intro q hq; rw [hbd] at hq; cases hq
  · -- the cut's ranges
    rcases ha with ha | ha
    · rcases RC.born_out hA hborn ha with ⟨q, hq, hlt, hin⟩ | h
      · exact .inl (covered_all hv hcov (RC.inLim_low hq hlt hin))
      · exact .inr (.inr h)
    · exact .inr (.inr ha)

/-- **A leaf at a cut**, checked by `nextChk`: `RC.next`. -/
theorem nextM {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hck : nextChk σ A B p S lim = true)
    (hfr : Fresh2 r.m st'.data r.O B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [nextChk, Bool.and_eq_true, List.isEmpty_iff] at hck
  obtain ⟨⟨⟨⟨⟨⟨hok, hcov⟩, hhi⟩, hσ⟩, hbd⟩, -⟩, -⟩ := hck
  exact RC.next hA hm hpc hok hcov hhi hσ hfr hal hbd hQ

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
