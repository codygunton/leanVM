module

public import ProverAsm.Layout.X64.Build.Back.EndMove
public import ProverAsm.Layout.X64.Build.Back.EndModel

/-!
# The build's end (S6) (x86-64): the build's own blocks given back

- `end_start`: from the facts after the bytecode counters (`BackF`, 2581) to the end's facts, without the windows'
region.
- `own_free`: `free` of a block that the build allocated (the windows', `g_powers`' buffer).
- `own_edge`: an edge between two of these cuts, a block dropped from the list (an empty one).
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

@[expose] public section

/-- The build's own blocks to give back: the windows', `g_powers`' buffer. -/
def ownL (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [(g 173, 16 * nCols), gbOf g]

end

public section

/-- The zero-length edge that drops the windows' region. -/
theorem start_ok : ∀ t < 2, edgeT (c2581 t) [] { e := { B := c2581F t } } (c2581 t).S = true ∧
    (c2581F t).rs.length ≤ pB (σB { B := c2581F t } (c2581 t).S) [] (c2581 t) (c2581F t) ∧
    ((List.range 264).all fun j ↦ (σB { B := c2581F t } (c2581 t).S).lookup j == if j = 173 then some (.ptr 23 0) else
    none) = true :=
      by decide +kernel

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {A B : Cut2}
      {st st1 : MachineState}
    {q : BitVec 64}

/-- **The end's start**: after the bytecode counters, the blocks but the steps' still to give back. -/
theorem end_start {t : Nat} (ht : t < 2)
    (hA : AtT cd m0 (c2581 t) (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (bcF a) (freed1 a)) g st) :
    ∃ g', AtT cd m0 (c2581F t) (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 ownL) g' st := by
  obtain ⟨o1, o2, o3⟩ := start_ok t ht
  have he : ∀ j < 264, gOf (σB { B := c2581F t } (c2581 t).S) ((c2581 t).envAt cd g st.data) j = g j := fun j hj ↦ by
    have hl := beq_iff_eq.1 (List.all_eq_true.1 o3 j (List.mem_range.2 hj))
    split at hl
    · rename_i h1
      rw [h1] at hl ⊢
      exact (gOf_some (beq_iff_eq.2 hl)).trans (BitVec.add_zero (g 173))
    · exact gOf_none hl
  refine ⟨_, hA.edge (t := { e := { B := c2581F t } }) hA.m hA.pc o1 (fresh2_none o2) (fun _ hq ↦
      absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil) fun _ _ _ ↦ ?_⟩
  obtain ⟨hB, hQ, hr, wins, b, l, σ, ba, hM, P, hln, hb⟩ := hA.p
  have H : EndF Q rt S σ0 T pool wp cell sc a cd tb m0 (ownL g) (freed1 a) l σ g st.data :=
    ⟨hB.base, hB.con0, hB.con1, hB.mlog, hQ, hr, hB.pub, hB.qlen, hB.addrs, P, wins, b, ba, hM,
      fun x hx ↦ hln x (by
        rw [← blocksE_same ((SameLen.refl b).bcF a (winsB a wins))]
        exact (blocksE_perm g ba _).mem_iff.2 hx), hb.wit⟩
  refine ⟨freed1 a, l, σ, List.perm_append_comm, ?_⟩
  have hx : ownL (gOf (σB { B := c2581F t } (c2581 t).S) ((c2581 t).envAt cd g st.data)) = ownL g := by
    unfold ownL gbOf
    rw [he 173 (by omega), he 22 (by omega), he 26 (by omega)]
  rw [hx]
  exact H.next (ys := []) (fun j hj ↦ he j (by omega)) (he 214 (by omega)) hB.base.1 P fun x hx0 hf hxl _ ↦
      ⟨hf.1, fun _ _ ↦ rfl⟩

/-- **`free` of the first of the build's own blocks.** -/
theorem own_free (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    {y : BitVec 64 × Nat} {ys : List (BitVec 64 × Nat)} (hA : AtT cd m0 A (EndG Q rt S σ0 T pool wp cell sc a cd tb m0
    fun _ ↦ y :: ys) g st)
    (hAr : A.rs = rsF) (hAl : A.labels = labs1) {lf : Leaf} (hstop : lf.stop = .call "free" B.i ∨
    lf.stop = .callAt (.label "free") B.i)
    (hok : callT A limF { e := { B := B, call := some "free" } } lf.S = true) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrs : B.rs.length ≤ pB (σB { B := B, call := some "free" } lf.S) [] A B)
    (ho : ∀ p ∈ σB { B := B, call := some "free" } lf.S, 264 ≤ p.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st1) (hrdi : reg st1.data .rdi = y.1) (hy0 : 0 < y.2) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 B (fun g' d ↦ EndG Q rt S σ0 T pool wp cell sc a cd tb m0
        (fun _ ↦ ys) g' d ∧
      ∀ j < 264, g' j = g j) g' st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  have h4 : A.rs[4]? = some (56, 1) := by rw [hAr]; rfl
  obtain ⟨fr, l, σ, hp, HE⟩ := hA.p
  obtain ⟨f1, -, -⟩ := rem_facts h hp
  have he : ∀ j < 264, gOf (σB { B := B, call := some "free" } lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦
      gOf_low ho _ hj
  have hla := HE.past.rt.1.2.1
  obtain ⟨wins, b', ba, e1, e2, e3⟩ := id HE.ex
  have hym : y ∈ y :: ys ++ blocksW g ba (bcF a (winsB a wins) b') := List.mem_append_left _ List.mem_cons_self
  have hfy := e3.fresh y hym hy0
  have hyb : ∀ {q}, InRange y.1 y.2 q → LooseF σ0 T sc fr m0 q := fun hq ↦ looseF_own (e3.byte hym hq).2.1
  have hlim : ∀ q, InLim (A.envAt cd g st.data) limF q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq ↦
    inLimF h hA h0 h4 HE.base.2.2.2.1 hq
  have h00 : ∀ {x : BitVec 64 × Nat}, 0 < x.2 → InRange x.1 x.2 x.1 := fun hx ↦ by simp [InRange, hx]
  refine (free_call (fr2 := fr) h hSr hfree hA h0 HE.base.1 (lim := limF) hlim hstop hok hrsp hrs hl HE.past hrdi hfy.1
      (fun q hq ↦ hyb hq) f1
    (fun _ hb ↦ hb) (fun hx _ ↦ absurd hx hfy.2.1) (e2 y hym) (fun r b n hr i hi ↦ ?_) fun σ2 st2 P2 hlive hdf same ↦
    ?_)
  · have hlt : r < 23 := by
      have hr' : (A.regions g)[r]? = some (b, n) := hr
      rw [Cut.regions_get] at hr'
      rcases Nat.lt_or_ge r 23 with h | h
      · exact h
      · rw [List.getElem?_eq_none (show A.rs.length ≤ r by rw [hAr]; exact h)] at hr'
        cases hr'
    rcases regF_cls hA (rest := []) (hAr.trans (List.append_nil _).symm) hAl HE.base HE.con0 HE.con1 hr hlt hi with hx |
        ⟨x, hx, hin⟩
    · exact .inl hx
    · have hx' : x ∈ blocksW g ba (bcF a (winsB a wins) b') := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [blocksW]
      have hb := e3.byte (List.mem_append_right _ hx') hin
      have hap : BlockApart y x := (List.pairwise_cons.1 e3.apart).1 x (List.mem_append_right _ hx')
      refine .inr ⟨fun hs ↦ ?_, x, hb.1, hin, fun e ↦ hap _ (e ▸ hin) hin⟩
      refine (loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          hb.2.1)).2.2 ?_
      unfold scratch at hs
      unfold scratchRet
      exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · refine ⟨⟨fr, l, σ2, hp, HE.next (xs := ys) (ys := [y]) (fun j hj ↦ he j (by omega)) (he 214 (by omega)) hdf P2 fun x
      hx0 hf hxl hap ↦
      ⟨?_, fun q hq ↦ ?_⟩⟩, he⟩
    · rw [hlive]
      exact (List.mem_erase_of_ne fun e ↦ hap y (List.mem_singleton_self _) x.1 (by rw [← e]; exact h00 hx0)
          (h00 hx0)).2 hf.1
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
          (hf.2.2.2.2 i hi))
      refine same _ (hf.2.2.1 i hi) (hla.1 _ hf.1 i hi) (fun hs ↦ hlo.2.2 ?_) (fun hx ↦ (hlim _ hx).elim hlo.1 hlo.2.1)
        fun hy ↦ hap y (List.mem_singleton_self _) _ hy (inR _ hi)
      unfold scratch at hs
      unfold scratchRet
      exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)

/-- **An edge** that drops an empty block. -/
theorem own_edge (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {y : BitVec 64 × Nat}
    {ys : List (BitVec 64 × Nat)} (hA : AtT cd m0 A (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ y :: ys) g st)
    (hAr : A.rs = rsF)
    {lf : Leaf} {t : Tgt} (hna : t.na = []) (hnb : t.nb = []) (hstop : lf.stop = .at t.e.B.i) (hok : edgeT A limF t lf.S
    = true)
    (hrs : t.e.B.rs.length ≤ pB (σB t.e lf.S) [] A t.e.B) (ho : ∀ p ∈ σB t.e lf.S, 264 ≤ p.1)
    (hl : lf.Holds (A.envAt cd g st.data) cd st1) :
    ∃ g', AtT cd m0 t.e.B (EndG Q rt S σ0 T pool wp cell sc a cd tb m0 fun _ ↦ ys) g' st1 := by
  have h0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hAr]; rfl
  have h4 : A.rs[4]? = some (56, 1) := by rw [hAr]; rfl
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨fr, l, σ, hp, HE⟩ := hA.p
  have he : ∀ j < 264, gOf (σB t.e lf.S) (A.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low ho _ hj
  have hlim : ∀ q, InLim (A.envAt cd g st.data) limF q → Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q := fun q hq ↦
    inLimF h hA h0 h4 HE.base.2.2.2.1 hq
  refine ⟨_, hA.edge hm hpc hok (fresh2_none hrs) (fun _ hq ↦ absurd (hna ▸ hq) List.not_mem_nil)
    (fun _ hq ↦ absurd (hnb ▸ hq) List.not_mem_nil) fun hk hso hdf ↦
    ⟨fr, l, σ, hp, HE.next (xs := ys) (ys := [y]) (fun j hj ↦ he j (by omega))
      (he 214 (by omega))
      (hdf.trans HE.base.1) (HE.past.own_write h hS8 (fun _ h ↦ h) (fun _ h ↦ h.elim) hk hso fun q hq ↦
          (hlim q hq).imp_right .inl)
      fun x hx0 hf hxl _ ↦ ⟨hf.1, fun q hq ↦ hso q fun hx ↦ ?_⟩⟩⟩
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) (looseF_own (sc := sc) (T := T)
      (hf.2.2.2.2 i hi))
  exact (hlim _ hx).elim hlo.1 hlo.2.1

end

end

#guard_axioms end_start
#guard_axioms own_free
#guard_axioms own_edge

end ProverAsm.Layout.X64.Build.Back
