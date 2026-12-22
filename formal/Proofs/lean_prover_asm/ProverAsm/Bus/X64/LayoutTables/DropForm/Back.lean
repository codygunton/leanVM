module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Top
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Start

/-!
# `drop_glue::<Form>`: after `dying_next`

A null result ends the loop: every block of the tree is freed and the function returns
(`back_ret`). Otherwise the result's node holds entry `k`'s key at its index, a region born from
the node's block (`back_step`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt HandleAt Hn count kvAt
  restBlocks inRange_off inRange_nat mem_foldl_erase nodup_of_apart)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

/-! ## The key's address -/

theorem keyBase_eval [Kraken.Labels] (env : Env) :
    keyBase.eval env = env.vars 20 + (env.vars 22 + env.vars 22 * 2) * 8 := by
  simp only [keyBase, eval_mkAdd64, eval_mkBin, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

theorem capAt_eval [Kraken.Labels] (env : Env) : capAt.eval env = keyBase.eval env + 8 := by
  simp only [capAt, eval_mkAdd64, Sym.eval]
  rfl

theorem ptrAt_eval [Kraken.Labels] (env : Env) : ptrAt.eval env = capAt.eval env + 8 := by
  simp only [ptrAt, capAt, eval_mkAdd64, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm (BitVec.ofNat 64 8) (keyBase.eval env)]
  rfl

/-- The key at index `i` of the node at `a`: `8 + 24 · i` bytes in. -/
theorem key_addr (a : BitVec 64) (i : Nat) :
    a + (BitVec.ofNat 64 i + BitVec.ofNat 64 i * 2) * 8 + 8 = off a (8 + 24 * i) := by
  rw [off, BitVec.add_assoc]
  congr 1
  rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

/-! ## The end -/

/-- The live blocks less those freed, the freed ones distinct and live: a permutation. -/
theorem live_perm : ∀ {F L : List (BitVec 64 × Nat)}, F.Nodup → (∀ f ∈ F, f ∈ L) →
    L.Perm (F ++ F.foldl List.erase L)
  | [], _, _, _ => by simp
  | f :: F, L, hnd, hin => by
    rw [List.nodup_cons] at hnd
    have hf := hin f List.mem_cons_self
    have ih := live_perm (L := L.erase f) hnd.2 fun x hx => by
      have hxf : x ≠ f := fun he => hnd.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hxf).mpr (hin x (List.mem_cons_of_mem _ hx))
    rw [List.foldl_cons, List.cons_append]
    exact (List.perm_cons_erase hf).trans (List.Perm.cons f ih)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

/-- The memory with every block of the tree freed: `drop_glue::<Form>`'s postcondition. -/
theorem post_of (C : Ctx rt S σ0 (formBlocks t) m0) {F : List (BitVec 64 × Nat)} {d : MachineData}
    (hM : Mem rt σ0 m0 (formBlocks t) F d) (hperm : F.Perm (formBlocks t)) (hsv : Saved m0 d)
    (hso : SameOutside m0.dmem d.dmem fun a => scratch m0 S a ∨ Out σ0 S m0 (formBlocks t) a ∨
      Unm m0 a) :
    DropFormPost rt S σ0 t m0 d := by
  obtain ⟨hdf, ⟨σ, ⟨hinv, hla, hgot⟩, hown, hlive⟩, -⟩ := hM
  have hT := C.T; have hS := C.S128
  have hnd := nodup_of_apart C.pw (formBlocks_pos t)
  refine ⟨σ, ⟨hsv, hinv, hla, hso.mono fun a ha => ?_, fun a ha => ?_, hgot⟩, ?_, hdf⟩
  · rcases ha with ha | (ha | ha | ⟨b, hb, hin⟩) | ha
    · exact .inr (.inl ha)
    · exact .inl ha
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [C.stk]; omega), C.stk] at ha ⊢
      omega
    · exact .inr (.inr (.inl ⟨b, hb, hin⟩))
    · exact .inr (.inr (.inr ha))
  · rcases hown a ha with h' | h' | ⟨b, hb, hin⟩
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨b, hperm.subset hb, hin⟩)
  · rw [hlive]
    exact (live_perm (hperm.nodup_iff.mpr hnd) fun f hf => (C.blk f (hperm.subset hf)).1).trans
      (List.Perm.append_right _ hperm)

/-- The function's return with its postcondition. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (t : Option Node) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropFormPost rt S σ0 t m0 st.data

theorem fact2 {g : Nat → BitVec 64} {d : MachineData} :
    fact rt σ0 t h m0 2 g d = ∃ k F, AtKey rt σ0 t h m0 k F (g 23) d := rfl
omit [Host] in
theorem μ2 {g : Nat → BitVec 64} {d : MachineData} : μ m0 2 g d = 4 * (len m0 d + 1) + 1 := rfl

/-- **After `dying_next`**: the return when the result is none, else the key of its entry. -/
theorem back_step (hp : Placed code k) (C : Ctx rt S σ0 (formBlocks t) m0)
    (hN : ∀ n, t = some n → NodeAt m0.dmem h none n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn back (fact rt σ0 t h m0 1) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 t m0 st' ∨ ∃ g', At2 k m0 128
      (Out σ0 S m0 (formBlocks t)) Hn ks (fact rt σ0 t h m0 2) g' st' ∧
      μ m0 2 g' st'.data < μ m0 1 g st.data) st := by
  obtain ⟨kk, F, hkk, hM, hF, hperm, hit, hh, hg20, hg22⟩ :=
    (fact1 ▸ hA.p : ∃ k F, Stepped rt σ0 t h m0 k F (g 20) (g 22) st.data)
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hbase := C.base_toNat
  have r0 : (back.envAt k g st.data).regions[0]? = some (base m0, 136) := frame0 hA (by decide)
  have hnd := nodup_of_apart C.pw (formBlocks_pos t)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBack ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcs, hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hcs, hpc⟩ => .done _ (.inr ?_), trivial⟩
  · -- the result none: the end
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
        (back.envAt k g st.data) = _ := hcs.1
    rw [LayoutOf.DyingNext.c_zero] at h0
    have hz : g 20 = 0 := BitVec.eq_of_toNat_eq (of_decide_eq_true h0 : (g 20).toNat = 0)
    have hge : cnt t ≤ kk := by
      refine Nat.not_lt.mp fun hlt => ?_
      obtain ⟨n, rfl, hs⟩ := step_some (h := h) hlt
      rw [hs] at hg20
      obtain ⟨-, -, -, -, -, ha0, -, -⟩ := kv_facts C (hN n rfl) (by simpa [cnt] using hlt)
      exact ha0 (by rw [← hz, hg20]; rfl)
    obtain ⟨hs1, -⟩ := step_none (t := t) (h := h) (k := kk) hge
    rw [hs1, keysOf_end hkk hge] at hperm
    simp only [Front.blocks, List.append_nil] at hperm
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
    have hM' := mem_leaf C hA (by decide) hm (lim := []) (by decide +kernel) (by decide) hF hM
    refine ⟨e1, e2, post_of C hM' hperm e3 (e4.mono fun a ha => ?_)⟩
    rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha | ha | ha
    · simp only [List.append_nil, back, mk, List.mem_singleton] at hq
      subst hq
      rw [r0] at hb
      cases hb
      refine .inl ?_
      unfold scratch
      rw [inRange_iff (by rw [C.stk]; omega), C.stk]
      dsimp only at h1 h2
      omega
    · exact ha.elim
    · exact .inr (.inl ha)
    · exact .inr (.inr ha)
  · -- the result's node: its key
    have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
        (back.envAt k g st.data) = _ := hcs.1
    rw [LayoutOf.DyingNext.c_zero] at h0
    have hnz : g 20 ≠ 0 := fun he => (of_decide_eq_false h0 : ¬(g 20).toNat = 0) (by rw [he]; rfl)
    have hlt : kk < cnt t := by
      refine Nat.not_le.mp fun hge => hnz ?_
      rw [hg20, (step_none (t := t) (h := h) (k := kk) hge).2]; rfl
    obtain ⟨n, rfl, hs⟩ := step_some (h := h) hlt
    simp only [cnt] at hlt hkk
    rw [hs] at hg20 hperm hit hh
    have hg22' := hg22 _ (by rw [hs])
    obtain ⟨x, sz, hx, hin, h544, ha0, h11, hu⟩ := kv_facts C (hN n rfl) hlt
    set a := (kvAt n h kk).1 with ha
    set i := (kvAt n h kk).2.2 with hi
    -- the node's block: the tree's, not freed
    obtain ⟨hX, -⟩ := part_facts hperm hnd
    obtain ⟨hbs, hbF, -⟩ := hX (a, sz) hin
    obtain ⟨-, hmapb, hnwb, -, -, -, hgab, hapb⟩ := C.blk (a, sz) hbs
    have hlt64 := C.blk_lt hbs
    dsimp only at hmapb hnwb hgab hapb hlt64
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by decide +kernel)
    have hM' := mem_leaf C hA (by decide) hm (lim := []) (by decide +kernel) (by decide) hF hM
    have hkb : ∀ j, j < sz → st'.data.dmem.get? (a + BitVec.ofNat 64 j) = m0.dmem.get? (a + BitVec.ofNat 64 j) :=
      fun j hj => hM'.2.2 (a, sz) hbs hbF j hj
    let g' := gOf σKs (back.envAt k g st.data)
    have hg'20 : g' 20 = g 20 := rfl
    have hg'22 : g' 22 = g 22 := rfl
    have hg'23 : g' 23 = off a (8 + 24 * i) := by
      show capAt.eval (back.envAt k g st.data) = _
      rw [capAt_eval, keyBase_eval]
      show g 20 + (g 22 + g 22 * 2) * 8 + 8 = _
      rw [hg20, hg22', key_addr]
      rfl
    have hnwa : a.toNat + sz ≤ 2 ^ 64 := hnwb
    have hka : (off a (8 + 24 * i)).toNat = a.toNat + (8 + 24 * i) := toNat_add_ofNat _ _ (by omega)
    have hu' : ∀ {o v}, o + 8 ≤ 24 → UsizeAt m0.dmem (off (off a (8 + 24 * i)) o) v →
        UsizeAt st'.data.dmem (off (off a (8 + 24 * i)) o) v := fun ho hv =>
      UsizeAt.of_eq hv fun j hj => by
        rw [off, off, addr_add, addr_add]
        exact hkb _ (by omega)
    have hcap := hu.1.1
    have hptr := hu.1.2.1
    have hin' : ∀ j < 24, InRange a sz (off a (8 + 24 * i) + BitVec.ofNat 64 j) := fun j hj => by
      rw [off, addr_add]; exact inRange_off (by omega) hlt64
    refine ⟨g', hA.next (B := ks) hm hpc e_back_ks ?_ ?_ (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ?_, ?_⟩
    · -- the key's region, born from the node's block
      intro r hr b nb hb
      have hr2 : r = 2 := by
        have := (Cut.regions_get ks.toCut g' r).symm.trans hb
        rcases Nat.lt_or_ge r 3 with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp [ks, mk, rs0]; omega)] at this; cases this
      subst hr2
      have hb' : (ks.regions g')[2]? = some (g' 23, 24) := rfl
      rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show gOf σKs (back.envAt k g st.data) 23 = off a (8 + 24 * i) from hg'23]
      refine ⟨fun j hj => ?_, by unfold NoWrap; rw [hka]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
        fun h' => absurd (show (2 : Nat) ∈ ks.born by simp [ks, mk]) h', fun _ j hj => .inl (.inr (.inr ⟨(a, sz), hbs, hin' j hj⟩))⟩
      · rw [off, addr_add, hkb _ (by omega)]
        have := hmapb (8 + 24 * i + j) (by omega)
        exact this
      · have hr2 : r2 < 2 := by
          have := (Cut.regions_get ks.toCut g' r2).symm.trans hb2
          rcases Nat.lt_or_ge r2 3 with h' | h'
          · omega
          · rw [List.getElem?_eq_none (by simp [ks, mk, rs0]; omega)] at this; cases this
        match r2, hr2 with
        | 0, _ =>
          have h17 : g' 17 = base m0 := by
            show g 17 = rspOf m0 - BitVec.ofNat 64 128
            rw [← hA.fixed.base, BitVec.add_sub_cancel]
          rw [show (ks.regions g')[0]? = some (g' 17, 136) from rfl, h17, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart at hapb ⊢
          rw [C.stk] at hapb
          rw [hka, hbase]
          omega
        | 1, _ =>
          have h18 : g' 18 = gotAddr "free" := by
            have := (std_regions hA (by decide)).2
            rw [show (back.regions g)[1]? = some (g 18, 8) from rfl, Option.some.injEq,
              Prod.mk.injEq] at this
            exact this.1
          rw [show (ks.regions g')[1]? = some (g' 18, 8) from rfl, h18, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          refine LayoutTables.apart_of_pt (by decide) (by decide) fun j hj j' hj' he => ?_
          exact hgab "free" (by simp [runtimeSyms]) j' hj' (he ▸ hin' j hj)
    · -- the aliases
      intro q hq
      have hb2 : (ks.envAt k g' st'.data).base 2 = g' 23 := Env.base_eq (n := 24) rfl
      have hcapE : capAt.eval (ks.envAt k g' st'.data) = g' 23 := by
        show _ = capAt.eval (back.envAt k g st.data)
        rw [capAt_eval, keyBase_eval, capAt_eval, keyBase_eval]
        rfl
      simp only [ks, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hb2, hcapE, show BitVec.ofInt 64 ((capAt, 2, (0 : Int)).2.2) = 0#64 from rfl, BitVec.add_zero]
      · rw [hb2, ptrAt_eval, hcapE]; rfl
    · -- the key's entry
      rw [fact2]
      refine ⟨kk, F, n, x, rfl, hlt, hx, hM', hF, by simpa [Front.blocks, keysOf] using hperm, ?_,
        ?_, ?_, hu.1.2.2.2.2.1, (a, sz), hin, fun j hj => ?_⟩
      · rw [hd]; exact hit
      · rw [show gOf σKs (back.envAt k g st.data) 23 = off a (8 + 24 * i) from hg'23]
        exact UsizeAt.of_eq hcap fun j hj => by rw [off, addr_add]; exact hkb _ (by omega)
      · rw [show gOf σKs (back.envAt k g st.data) 23 = off a (8 + 24 * i) from hg'23]
        exact hu' (o := 8) (by omega) hptr
      · rw [show gOf σKs (back.envAt k g st.data) 23 = off a (8 + 24 * i) from hg'23]
        exact hin' j hj
    · rw [μ2, μ1]
      simp only [hnz, ↓reduceIte]
      have : len m0 st'.data = len m0 st.data := by unfold len; rw [hd]
      omega

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
