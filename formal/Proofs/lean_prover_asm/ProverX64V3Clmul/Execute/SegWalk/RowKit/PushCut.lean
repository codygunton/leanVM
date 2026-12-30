module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PreRow

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the push's edges' frame

- `next_rsp`: `next` with RSP `R` at the new cut for its facts;
- `Push.chg`: a byte a call into the runtime changed during the push is the callees' outer memory,
  unmapped at the entry, or in the call's ranges;
- `callRt`: a call into the runtime from a cut over the base regions, as `At2.callS`;
- `fresh2_nb`: a cut's new region inside a block of the push.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : DC}

namespace DC

/-- **A leaf at a cut, RSP `R` there** for the cut's facts. -/
theorem next_rsp {A B : Cut2} {more : List (Nat × Nat)} (hrsB : B.rs = rs0 ++ more)
    (hrspB : B.S.reg .rsp = some (.ptr 0 8)) {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hcov : (low (A.dirty ++ lim)).all (covered σ [] A B) = true)
    (hhi : highBorn A (A.dirty ++ lim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hfr : Fresh2 r.m st'.data r.O B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hQ : rspOf st'.data = r.c.R → Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  have h1 := RC.next (Q' := fun _ _ ↦ True) hA hm hpc hok hcov hhi hσ hfr hal hbd trivial
  exact RC.next hA hm hpc hok hcov hhi hσ hfr hal hbd (hQ (RC.rsp_at hrsB hrspB h1))

variable {b : PB} {σc σ' : RtState} {nb : List Region} {d d' : MachineData}

/-- **A byte a call into the runtime changed** during the push, its gifts table `t`'s frame bytes
(in `X`) or `ob`'s. -/
theorem Push.chg (hb : r.BaseOk b) (H : r.Push b σc nb d) (hr : rspOf d = r.c.R - 8#64)
    {G Gr : BitVec 64 → Prop} (hrt : RtPostRel r.c.rt r.c.S σc σ' G Gr d d')
    {X : BitVec 64 → Prop} (hG : ∀ p, G p → X p ∨ InRegions r.ob p) {a : BitVec 64}
    (hne : d'.dmem.get? a ≠ d.dmem.get? a) : r.O a ∨ Unm r.m a ∨ X a := by
  have hc : σc.own a ∨ scratch d r.c.S a ∨ G a ∨ (d.dmem.get? a).isNone := by
    by_contra hn
    exact hne (hrt.2.2.2.1 a hn)
  rcases hc with h | h | h | h
  · exact (H.own hb h).elim .inl (.inr ∘ .inl)
  · exact .inl (scratch_O hr h)
  · rcases hG a h with h | ⟨y, hy, hin⟩
    · exact .inr (.inr h)
    · exact .inl (.inr ⟨y, mem_ob hy, hin⟩)
  · exact .inr (.inl (isNone_of_kept hb.kept (isNone_of_kept H.kept h)))

/-- **A call into the runtime** from a cut `A` over the base regions: what it changed is the
callees' outer memory, unmapped at the entry, or in its ranges `clim`; at `B` with the facts `Q'`,
or a stop entry. -/
theorem callRt {E : RunCfg} (P : r.Loc) {A B : Cut2} (hrs : A.rs = rs0)
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σ res [] A B p S lim clim [] = true)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : E.SpecStop (Kraken.label! l) Pc Qc) (hPc : Pc st1.data)
    (hchg : ∀ m2 : MachineData, Qc st1.data m2 → m2.df = false ∧ Saved st1.data m2 ∧
      ∀ a, m2.dmem.get? a ≠ st1.data.dmem.get? a →
        r.O a ∨ Unm r.m a ∨ InLim (A.envAt k g st.data) clim a)
    (hcov : (low (A.dirty ++ lim ++ clim)).all (covered σ (exOf res []) A B) = true)
    (hborn : highBorn A (A.dirty ++ lim ++ clim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    (hbd : B.bounds = [])
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      Fresh2 r.m st2.data r.O B (gC σ res [] (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually E.tr (fun st2 ↦
      r.At k B Q' (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, -, -⟩ := hA.p
  set V := A.envAt k g st.data with hV
  have hreg := RC.regions_gh (k := k) (B := A) (more := []) (by rw [hrs]; rfl) hg (d := st.data)
  refine Eventually.bindR (At2.callSR hA (Stp := E.Stp) (B := B) (σ := σ) (res := res) (resM := [])
    (p := p) (cp := []) (H' := r.OutU) (P' := r.PF Q') (Rc := Rc r.toRC V) hm hpc hspec hPc hi hok ?_)
    fun st2 h ↦ .done _ h
  intro st2 hq
  obtain ⟨hdf2, hsv, hch⟩ := hchg st2.data hq
  obtain ⟨hfr, hal, hQ⟩ := hB st2 hq
  have hv := gC_gok σ res [] V st2.data
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ h.1, fun j b n hb i' hi' h ↦ h.2 j b n hb i' hi' rfl,
    hsv.2, hsv.1⟩, ?_, hfr, hal, ?_, fun a ha ↦ ?_, RC.gh_gC hσ hg, hdf2, hQ⟩
  · -- what the callee changed
    by_contra hne
    have hOU : r.O a ∨ Unm r.m a → False := fun hO ↦ by
      by_cases hreg' : ∃ (j : Nat) (b : BitVec 64) (n : Nat), V.regions[j]? = some (b, n) ∧
          ∃ i' < n, b + BitVec.ofNat 64 i' = a
      · obtain ⟨j, b, n, hb, i', hi', rfl⟩ := hreg'
        have hj : j < 3 := by
          rw [hreg] at hb
          have := (List.getElem?_eq_some_iff.mp hb).1
          simpa using this
        obtain ⟨n1, n2⟩ := RC.low_regions P (by rw [hrs]; rfl) hg hj hb i' hi'
        exact hO.elim n1 n2
      · exact ha (.inr (.inl ⟨hO, fun j b n hb i' hi' he ↦ hreg' ⟨j, b, n, hb, i', hi', he⟩⟩))
    rcases hch a hne with hO | hO | hc
    · exact hOU (.inl hO)
    · exact hOU (.inr hO)
    · exact ha (.inl hc)
  · intro c hc; cases hc
  · intro q hq; rw [hbd] at hq; cases hq
  · -- the cut's ranges
    rcases ha with ha | ha
    · rcases RC.born_out hA hborn ha with ⟨q, hq, hlt, hin⟩ | h
      · exact .inl (covered_all hv hcov (RC.inLim_low hq hlt hin))
      · exact .inr (.inr h)
    · exact .inr (.inr ha)

/-- **A cut's new region inside a block of the push**: `len` bytes at `o` of `y ∈ nb`, apart from
the regions `more` before it. -/
theorem fresh2_nb (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc nb d) {B : Cut2}
    {more : List (Nat × Nat)} {j len : Nat} (hlen : 0 < len)
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro)
    (hborn : (3 + more.length) ∈ B.born) {g' : Nat → BitVec 64} (hg : r.Gh g')
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    {y : Region} (hy : y ∈ nb) {o : Nat} (ho : o + len ≤ y.2)
    (hj : g' j = y.1 + BitVec.ofNat 64 o) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  obtain ⟨hm, hnw, -⟩ := H.blk hy
  have hin : ∀ i < len, InRange y.1 y.2 (g' j + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  have hpos : 0 < y.2 := by omega
  have hsub := nw_sub hnw ho hlen
  -- the block's bytes: outer memory or unmapped at the entry; the base regions' are neither
  have hap : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n →
      (∀ i < n, ¬ r.O (a + BitVec.ofNat 64 i) ∧ ¬ Unm r.m (a + BitVec.ofNat 64 i)) →
      Apart y.1 y.2 a n := fun hnwA hn hno ↦
    apart_of_bytes (x := y) (b := (_, _)) hnw hnwA hpos hn fun q hq hqa ↦ by
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_toNat hnwA).1 hqa).1
        ((inRange_toNat hnwA).1 hqa).2
      rcases H.byte hb hy hq with h | h
      · exact (hno i hi).1 h
      · exact (hno i hi).2 h
  have hFr := hap (n := 2808) (by have := P.fr.noWrap; exact this) (by decide) fun i hi ↦
    ⟨RC.out_frame P i hi, not_isNone_of_isSome (by
      have := P.fr.mapped i hi; rwa [show frameReg r.c.R = (r.c.R - 8#64, 2808) from rfl] at this)⟩
  have hSg := hap (n := 272) (P.on.held.disj.1 _ List.mem_cons_self) (by decide) fun i hi ↦
    ⟨RC.out_seg P i hi, not_isNone_of_isSome (P.on.held.mapped _ List.mem_cons_self i hi)⟩
  have hGt := hap (n := 8) (RC.got_facts P).2.1 (by decide) fun i hi ↦
    ⟨(RC.got_facts P).2.2.2.2 i hi, not_isNone_of_isSome ((RC.got_facts P).1.1 i hi)⟩
  refine RC.fresh2_at hrs h2ro hg (fun i hi ↦ mapped_byte hm (hin i hi)) (by rw [hj]; exact hsub.1)
    (by rw [hj]; exact apart_sub hnw ho hlen hFr) (by rw [hj]; exact apart_sub hnw ho hlen hSg)
    (fun _ ↦ by rw [hj]; exact apart_sub hnw ho hlen hGt) hM (fun h ↦ absurd hborn h)
    fun _ i hi ↦ ?_
  rcases H.byte hb hy (hin i hi) with h | h
  · exact .inl h
  · exact .inr (Option.isNone_iff_eq_none.1 h)

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
