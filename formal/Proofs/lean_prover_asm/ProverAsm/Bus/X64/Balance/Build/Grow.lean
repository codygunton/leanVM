module

public import ProverAsm.Bus.X64.Balance.Build.Blocks
public import ProverAsm.Bus.X64.Balance.Steps.FilledBlock

/-!
# `prove_balance`'s blocks' `Vec` full: `grow_one` (1138 to 1157)

The blocks' `Vec` (`648(%rsp)`) is full at the push: `grow_one` moves its `LeafBlock`s to a new buffer with room and
frees the old one. The older blocks keep their bytes, so the weights, the offsets and the `LeafBlock`s' terms do; the
`LeafBlock`s' own bytes are in the new buffer. At most `201` blocks: no `CapacityOverflow`.

- `LBAt.move`: a `LeafBlock` at its bytes' new place;
- `e1138_1157`: the call; `push_run`: the push, grown or not, to the store.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq)
open ProverAsm.Contract.Bus.BalanceCallees (LeafBlockGrowOneSpec leafBlockGrowOneLabel)
open ProverAsm.Statement.RawVec (GrowOnePreFor GrowOnePostFor)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Transcript.X64Tier (LimbsAt)

@[expose] public section

/-- **A `LeafBlock` moved**: its 88 bytes at `p` in `d` at `p'` in `d'`, its terms' blocks kept. -/
theorem LBAt.move {X : List (BitVec 64 × Nat)} {d d' : DataMem} {p p' : BitVec 64}
    {lb : ProverAsm.Model.Bus.Leaves.LeafBlock} (h : LBAt X d p lb) (hp : Moved d p d' p' 88)
    (hk : ∀ q, InBlk X q → d'.get? q = d.get? q) : LBAt X d' p' lb := by
  obtain ⟨tp, hlb, hin, hnw⟩ := h
  refine ⟨tp, lb_move hlb hp ?_, hin, hnw⟩
  rcases Nat.eq_zero_or_pos lb.terms.size with h0 | h0
  · intro _ ho
    rw [h0] at ho
    omega
  · exact (hin h0).agree hnw hk

/-- A ghost after a call that neither a register's nor a memory's result gives. -/
theorem gC_hasGM [Kraken.Labels] {A B : Cut2} {ex : List Nat} {vs : List (Nat × Sym)} {lf : Leaf}
    (h : hasG A B ex vs lf = true) {resM : List (Nat × Nat × Nat)} {j : Nat}
    (hj : resM.find? (fun q => q.2.2 == j) = none) (env : Env) (d : MachineData) {v : Sym} (hv : (j, v) ∈ vs) :
    gC (sigmaOf A B lf.S ex) [] resM env d j = v.eval env := by
  have := List.all_eq_true.mp h _ hv
  simp only [beq_iff_eq] at this
  unfold gC
  rw [List.find?_nil, hj]
  exact congrArg (fun s => s.eval env) this

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat} {V : BlkV}

/-- `BaseB` is `BaseE []`. -/
theorem At2.baseE {B : Cut2} {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B Q) g st (rtRel σ0.own)) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [] B Q) g st (rtRel σ0.own) := by
  obtain ⟨a1, a2, σ, L, a3, a4, a5⟩ := hA.p
  exact { hA with p := ⟨a1, a2, σ, L, a3, by rwa [List.append_nil], a5⟩ }

omit [Host] in
/-- The blocks but the `Vec`'s buffer hold what the parts before the push hold. -/
theorem vec_erase {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    (hB : Blocks σ0 m0 σ d L) (hP : PA a L g) (hV : VecI a L g) :
    PA a ((VecHdr.block ⟨g 1081, g 1082⟩ 88).foldl List.erase L) g ∧
      ∀ y ∈ L, y ≠ (g 1082, 88 * (g 1081).toNat) → y ∈ (VecHdr.block ⟨g 1081, g 1082⟩ 88).foldl List.erase L := by
  by_cases hc : g 1081 = 0
  · have e : VecHdr.block ⟨g 1081, g 1082⟩ 88 = [] := by unfold VecHdr.block; simp [hc]
    rw [e]
    exact ⟨hP, fun y hy _ => hy⟩
  · have hc' : (g 1081).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq h0)
    rw [block_pos hc]
    simp only [List.foldl_cons, List.foldl_nil]
    have hsub : ∀ y ∈ L, y ≠ (g 1082, 88 * (g 1081).toNat) → y ∈ L.erase (g 1082, 88 * (g 1081).toNat) :=
      fun y hy hne => (List.mem_erase_of_ne hne).mpr hy
    obtain ⟨L1, L2, hL, hP2⟩ := hV.2.2.resolve_left hc'
    refine ⟨hP2.keep (fun y hy => hsub y (by rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      fun he => ?_) (fun _ _ => rfl) fun _ _ => rfl, hsub⟩
    have hpw := hB.1
    rw [hL] at hpw
    have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 y hy
    rw [he] at this
    unfold Apart at this
    dsimp only at this
    omega

/-- **The push with the `Vec` full** (1138 to 1157): `grow_one`, after which the `Vec` has room and holds the same
`LeafBlock`s in its new buffer. -/
theorem e1138_1157 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hgrow : LeafBlockGrowOneSpec rt Sr)
    {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk (c1138 s) (.callTo (call1138 s)) lf = true) (hmiss : missesR [8] lf = true)
    (hc1 : condIn fullV false lf = true) (hg : hasG (c1138 s) (c1157 s) [1081, 1082] w1138vs1 lf = true)
    (hfo : frameOnly lf = true) (hstop : lf.stop = .call leafBlockGrowOneLabel 1157)
    (hfree : frameFree 656 16 lf = true) {st1 : MachineState}
    (hl : lf.Holds ((c1138 s).envAt k g st.data) k st1) :
    Eventually (step1 Host.exe) (fun st2 => (∃ p' g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1157 s)
      (BaseE rt S σ0 m0 a [] (c1157 s) (WQB a ⟨p', V.lbs, V.X⟩ s (Q1157 a ⟨p', V.lbs, V.X⟩ s))) g' st2
        (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  set env := (c1138 s).envAt k g st.data with henv
  have hrs : (c1138 s).rs = rsF ++ [(1411, 8), (1412, 40)] := rfl
  have hkm := keepS_mem hs
  have hfull : g 1002 = g 1081 := by
    have hc := cond_of hl.2.1 hc1
    simp only [fullV, SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_false', beq_iff_eq] at hc
    exact hc
  have hb0 : env.base 0 = g 17 :=
    Env.base_eq (show ((c1138 s).regions g)[0]? = some (g 17, fsz + 72) by rw [Cut.regions_get, hrs, rsF_eq]; rfl)
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 656 := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .ptr 0 656)
      (by simp [call1138]))]
    show env.base 0 + BitVec.ofInt 64 656 = _
    rw [hb0]; rfl
  have hfits : GrowOneFitsB 88 8 ⟨g 1081, g 1082⟩ := by
    obtain ⟨-, -, σ, L, -, -, ⟨⟨hq, -⟩, -⟩⟩ := hA.p
    have hn := hq.1.2.2.2.2.1
    have hle : V.lbs.length ≤ 201 := by
      rw [hq.2.1.2.2.2.2.2.2]
      exact lbsUp_length_le h hs hq.2.1.1.le
    exact growOneFitsB_of (n := V.lbs.length) (by show (g 1081).toNat = _; rw [← hfull, hn]) (by omega)
  refine (grown_stepE (sz := 88) (align := 8) (o := 656) (gc := 1081) (gp := 1082) (XA := [8])
    (Pre := fun σ hd => GrowOnePreFor 88 rt Sr σ hd) (Post := fun σ hd => GrowOnePostFor 88 8 rt Sr σ hd)
    (Fits := fun hd _ => GrowOneFitsB 88 8 hd)
    (Q' := fun σ L g d => WQB a ⟨g 1082, V.lbs, V.X⟩ s (Q1157 a ⟨g 1082, V.lbs, V.X⟩ s) σ L g d) h hSr
    (fun σ hd => SpecOrStop.inB (hgrow σ hd) _) hA hrs rfl (by decide) (by decide) (by decide)
    (by simp [c1138, frameW]) (by simp [c1138, frameW]) (c := call1138 s) hok hl hstop rfl rfl rfl rfl rfl hmiss hfo
    (fun t ht => by simpa using List.all_eq_true.mp hfree t (List.mem_range.mpr ht))
    (fun σ L hs1 hq r b n h7 h8 hr => ?_) (List.append_nil _).symm (fun h0 => alignL_ok h (by omega) h0) rfl
    (fun σ L hq x hx => ?_) hrdi hfits
    (fun σ hdf hrt hraw h63 hbl hdis hno hgot => ⟨hdf, hrt, hraw, h63, hbl, hdis, hno, hgot⟩)
    (fun σ d2 hq => GrownPost.mono (fun c (hc : c = max (2 * (g 1081).toNat) 4) => by
      rw [hc]
      rcases Nat.lt_or_ge (g 1081).toNat 4 with h4 | h4
      · exact Nat.lt_of_lt_of_le h4 (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)) hq) ?_).mono fun _ h => ?_
  · -- region 7, the block's offset, in a block other than the buffer
    obtain ⟨⟨⟨⟨hP, hV, -⟩, hBF, -, -, h1411⟩, -⟩, -⟩ := hq
    have hb := hBF.1
    have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
    have hx := ((vec_erase hs1.2.2.1 hP hV).1.1.2 s hs hne).1
    have hnw := (hs1.2.2.1.2 _ (hP.1.2 s hs hne).1).2.1.2.1
    unfold NoWrap at hnw
    dsimp only at hnw
    have hr8 : r < 9 := by
      rw [Cut.regions_get] at hr
      exact Classical.byContradiction fun hc => by
        rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hr
        cases hr
    obtain rfl : r = 7 := by
      rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl
      · rfl
      · exact absurd (List.mem_singleton_self _) h8
    rw [Cut.regions_get, hrs, rsF_eq] at hr
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨_, hx, ?_, ?_⟩ <;> rw [h1411, toNat_add_lt' _ (by omega)] <;> dsimp only <;> omega
  · obtain ⟨⟨⟨⟨-, hV, -⟩, -⟩, -⟩, -⟩ := hq
    unfold VecHdr.block at hx
    split at hx
    · exact absurd hx List.not_mem_nil
    · rw [List.mem_singleton] at hx
      subst hx
      exact hV.mem.resolve_left fun h0 => ‹¬_› (BitVec.eq_of_toNat_eq h0)
  · intro st2 σ σ' L h' hs1 hq hs2 hkeep hkB hroom hcap' hby hmap hnwL hnwN hal g1081 g1082
    obtain ⟨⟨hq, hwv⟩, hβ⟩ := hq
    have hin : InputsKept a m0 st.data.dmem := by
      obtain ⟨-, -, -, -, hst, -⟩ := hA.p
      exact hst.2.2.2.1
    obtain ⟨hP0, hsub⟩ := vec_erase hs1.2.2.1 hq.1.1 hq.1.2.1
    set L0 := (VecHdr.block ⟨g 1081, g 1082⟩ 88).foldl List.erase L with hL0
    obtain ⟨hlim, hlow, hex, -⟩ := leafOk_call_low hok
    set g' := (call1138 s).ghosts (c1138 s) lf.S env st2.data with hg'
    have hv : ∀ j v, (j, v) ∈ w1138vs1 → j ≠ 1081 ∧ j ≠ 1082 → g' j = v.eval env := fun j v hj hne =>
      gC_hasGM hg (by
        simp only [call1138, List.find?_cons, List.find?_nil, beq_false_of_ne (Ne.symm hne.1),
          beq_false_of_ne (Ne.symm hne.2)]) _ _ hj
    have hlo : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
    have hk : ∀ j ∈ keepA ++ [1001, 1002], g' j = g j := fun j hj => hv j (.var j) (by
      have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
      simp only [w1138vs1, List.mem_append, this, or_true]) (by
      revert j; decide)
    have hkA : ∀ j ∈ keepA, g' j = g j := fun j hj => hk j (List.mem_append_left _ hj)
    have hkB' : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
      have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
      simp only [w1138vs1, keepBV, List.mem_append, this, true_or, or_true]) (by revert j; decide)
    have e1002 : g' 1002 = g 1002 := hk 1002 (by simp)
    have e32 : g' 32 = g 31 := hv 32 (.var 31) (by simp [w1138vs1]) (by decide)
    have ecap : (g' 1081).toNat = h'.cap.toNat := by
      rw [g1081, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h'.cap.isLt]
    obtain ⟨hB2, hap⟩ := (show Blocks σ0 m0 σ' st2.data L0 ∧ ∀ x ∈ L0, Apart h'.ptr (88 * h'.cap.toNat) x.1 x.2 from
      ⟨Blocks.tail hs2.2.2.1, fun x hx => (List.pairwise_cons.mp hs2.2.2.1.1).1 x hx⟩)
    obtain ⟨hPA, hV, h1001, h82, hlen, hX⟩ := hq.1
    have hX0 : ∀ x ∈ V.X, x ∈ L0 := fun x hx => hsub x (hX x hx).1 (hX x hx).2
    have hkX : ∀ q, InBlk V.X q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
      hkeep q (inBlk_sub hX0 hq)
    obtain ⟨hkm1, hkm2, hkm3, hkm4⟩ := keepA_mem hs
    have hFS : FS a V s g' st2.data.dmem := fields_of h hs hA hin hnwL hq hwv hkX (fun q hq => hv q.1 q.2
      (by simp only [w1138vs1, List.mem_append]; exact .inl (.inl (.inl hq))) (by revert q; decide)) e32
    have hwv0 : WV a .nil g' st2.data.dmem :=
      WV.keepL (V := .nil) hB2 ⟨hwv.1, hwv.2.1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hP0.wl
        (fun j hj => hkA _ (keepA_wv _ hj)) hkeep
    have hmv : Moved st.data.dmem V.p st2.data.dmem (g' 1082) (88 * (g 1081).toNat) := fun o ho => by
      have h1 := moved_of_bytes hby hmap o ho
      rw [g1082, h1, ← h82]
      refine hkB _ ?_
      exact inBlk_of (hV.mem.resolve_left (by omega)) (hnwL _ (hV.mem.resolve_left (by omega))) ho
    refine ⟨⟨⟨hP0.keep (fun x hx => List.mem_cons_of_mem _ hx) hkA hlo, ⟨?_, ?_, .inr ⟨[], L0, ?_, ?_⟩⟩,
      ⟨rfl, by rw [e1002]; exact hlen, fun x hx => ⟨List.mem_cons_of_mem _ (hX0 x hx), fun he => ?_⟩⟩, ?_,
      hq.2.1.shift e32 (hv 33 (.var 32) (by simp [w1138vs1]) (by decide)) hkB' (hkA _ hkm1) (hkA _ hkm4) (hkA _ hkm2),
      hFS⟩, hwv0.1, hwv0.2.1, fun j hj => ?_⟩, ?_⟩
    · rw [e1002, ecap, hfull]; exact hroom.le
    · rw [ecap]; exact hcap'
    · rw [ecap, g1082]; rfl
    · exact hP0.keep (fun x hx => hx) hkA hlo
    · have := hap x (hX0 x hx)
      rw [he, ecap, g1082] at this
      unfold Apart at this
      dsimp only at this
      omega
    · rw [e1002, ecap, hfull]; exact hroom
    · have hj' : j < (g 1081).toNat := by rw [← hfull, hlen]; exact hj
      exact (hwv.2.2 j hj).move (hmv.sub (by omega)) hkX
    · exact LimbsAt.of3 hβ (hkB' 1142 (by decide)) (hkB' 1143 (by decide)) (hkB' 1144 (by decide))
  · rcases h with ⟨g', hB⟩ | h
    · exact .inl ⟨g' 1082, g', At2.baseE hB⟩
    · exact .inr h

/-- **The push to the store**: with room, or after `grow_one`; the `LeafBlock`s so far unchanged. -/
theorem push_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    (hgrow : LeafBlockGrowOneSpec rt Sr) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
      (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a V s (Q1138 a V s))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ p' g',
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1159 s)
        (BaseE rt S σ0 m0 a [] (c1159 s) (WQB a ⟨p', V.lbs, V.X⟩ s (Q1159 a ⟨p', V.lbs, V.X⟩ s))) g' st'
          (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  refine (step_c1138 hp h hS hs hA fun h1 h2 h3 h4 h5 h6 h7 st1 hl =>
    e1138_1157 h hSr hgrow hs hA h1 h2 h3 h4 h5 h6 h7 hl).bind fun st2 h2 => ?_
  rcases h2 with (⟨p', g', h2⟩ | h2) | ⟨g', h2⟩
  · exact (step_c1157 hp h hS hs h2).mono fun _ ⟨g'', h3⟩ => .inr ⟨p', g'', h3⟩
  · exact .done _ (.inl h2)
  · exact .done _ (.inr ⟨V.p, g', h2⟩)

end

end

end ProverAsm.Bus.X64.Balance.Steps
