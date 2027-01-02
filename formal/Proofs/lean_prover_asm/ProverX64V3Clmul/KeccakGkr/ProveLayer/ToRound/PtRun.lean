module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadsRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FirstCut
import ProverAsm.Heavy

/-!
# The first table's point and tasks in `prove_layer` (x86-64)

- `PtHeld`: what the code has after `eq_table`'s call; `PadsAt.point`: from the padding rows (`4951`) to it (`4983`);
- `TaskAt`: after the two divisions (`5011` or `5016`); `PtHeld.tasks`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog layerView)
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Callees (WRow zeroRow)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt inRange_sub scratchBlocks)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_lt nv_ite nv_eq)
open ProverX64V3Clmul.Trace (eval_load)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- The blocks that the code holds: the tasks' weights `eb`, the products' powers `w`. -/
abbrev ptBl (a : LayerArgs) (P : Ptrs2) (B V C w eb : BitVec 64) : List Region := (eb, 24 * 2 ^ (firstPt a).length) :: (w, 384) :: mBl a P B V C

/-- **What the code has after the table's point**: the padding rows `padsW`, the layout at `1784`, the closure's words that are written before the call, the tasks' weights. -/
structure PtHeld [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs2) (B V C : BitVec 64) (x : LayerState) (w eb : BitVec 64) (padsW : Array WRow) (md : MachineData) : Prop where
  core : PadCore a d m0 P B V C x w md
  rows : RowsAt md.dmem a.pads.1 padsW 2
  padsOf : ∃ padsIn, (∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow)) ∧ padsW = firstPads a d x padsIn
  layout : FW m0 md 1784 (firstL a).m ∧ FW m0 md 1792 (firstL a).live ∧ FW m0 md 1800 2
  group : FW m0 md 1120 (min (firstL a).m 4)
  write : FW m0 md 1528 (lf m0 1032).toNat ∧ FW m0 md 1536 (lf m0 1088).toNat
  one : FW m0 md 1856 (lf m0 1464).toNat
  eq : FW m0 md 1248 (2 ^ (firstPt a).length) ∧ FW m0 md 1256 eb.toNat ∧ FW m0 md 1264 (2 ^ (firstPt a).length)
  eqs : ∀ b < 2 ^ (firstPt a).length, ElemAt md.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (firstL a) (a.claim.point.drop 5)).getD b 0)

/-- The frame's ranges of `PtHeld`. -/
abbrev ptR : List (Nat × Nat) := pkR ++ [(1784, 1808), (1120, 1128), (1528, 1544), (1856, 1864), (1248, 1272)]

/-- What a stretch keeps: the scratch's padding rows and the blocks. -/
abbrev ptK (a : LayerArgs) (P : Ptrs2) (B V C w eb : BitVec 64) : List Region := (a.pads.1, 8 * a.pads.2) :: ptBl a P B V C w eb

end

public section

theorem PtHeld.eff [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {B V C : BitVec 64} {x : LayerState} {w eb : BitVec 64} {padsW : Array WRow} {rt : Runtime} {S : Nat} {W : List (Nat × Nat)}
    (H : PtHeld a d m0 P B V C x w eb padsW m) (hs : a.pads.2 = 9600) (E : Eff (a.call rt S m0) (ptK a P B V C w eb) W m.dmem m'.dmem) (hW : offR ptR W = true) : PtHeld a d m0 P B V C x w eb padsW m' := by
  have hd := E.fr hW
  have t : ∀ {o v : Nat}, inR ptR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  have hp := E.blk (b := (a.pads.1, 8 * a.pads.2)) (List.mem_cons_self ..)
  have hb := E.blk (b := (eb, 24 * 2 ^ (firstPt a).length)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨H.core.eff E (List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (List.mem_append_left _ hab)) fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
    fun z hz ↦ ⟨(H.rows z hz).1, fun j hj ↦ wordSame hp ((H.rows z hz).2 j hj) fun i hi ↦ by
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
      exact inRange_of_lt _ (show 38400 * z + (8 * j + i) < 8 * a.pads.2 by omega)⟩, H.padsOf,
    ⟨t (by decide) H.layout.1, t (by decide) H.layout.2.1, t (by decide) H.layout.2.2⟩, t (by decide) H.group, ⟨t (by decide) H.write.1, t (by decide) H.write.2⟩, t (by decide) H.one,
    ⟨t (by decide) H.eq.1, t (by decide) H.eq.2.1, t (by decide) H.eq.2.2⟩, fun b hb' ↦ elemSame' (b := (eb, 24 * 2 ^ (firstPt a).length)) hb (show 24 * b + 24 ≤ 24 * 2 ^ (firstPt a).length by omega) (H.eqs b hb')⟩

/-- Eight digits whose number is below `2 ^ 32`: the low four are the number. -/
theorem sum_low4 (f : Nat → Nat) {v : Nat} (h : ((List.range 8).map fun i ↦ f i * 256 ^ i).sum = v) (hv : v < 2 ^ 32) : ((List.range 4).map fun i ↦ f i * 256 ^ i).sum = v := by
  have e : ((List.range 8).map fun i ↦ f i * 256 ^ i).sum = ((List.range 4).map fun i ↦ f i * 256 ^ i).sum + 2 ^ 32 * ((List.range 4).map fun i ↦ f (4 + i) * 256 ^ i).sum := by
    rw [show List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) from rfl, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
    refine congrArg (((List.range 4).map fun i ↦ f i * 256 ^ i).sum + ·) (congrArg List.sum (List.map_congr_left fun i _ ↦ ?_))
    show f (4 + i) * 256 ^ (4 + i) = _
    rw [Nat.pow_add, show 256 ^ 4 = 2 ^ 32 by decide, Nat.mul_left_comm]
  rw [e] at h
  rcases Nat.eq_zero_or_pos ((List.range 4).map fun i ↦ f (4 + i) * 256 ^ i).sum with h0 | h0
  · rwa [h0, Nat.mul_zero, Nat.add_zero] at h
  · have := Nat.le_mul_of_pos_right (2 ^ 32) h0
    omega

/-- The low half of a word that fits it. -/
theorem word_low4 {dm : DataMem} {p : BitVec 64} {v : Nat} (h : WordAt dm p 8 v) (hv : v < 2 ^ 32) : WordAt dm p 4 v :=
  ⟨fun i hi ↦ h.1 i (by omega), sum_low4 (fun i ↦ ((dm.get? (p + BitVec.ofNat 64 i)).getD 0).toNat) h.2 hv⟩

variable [Host] {k : Nat} {rt : Runtime} {S Si Sc : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w eb : BitVec 64} {padsW : Array WRow}

omit [Host] in
theorem firstL_m (h5 : 5 ≤ packLog a.steps) : (firstL a).m = 2 ^ (packLog a.steps - 4) := by
  show 2 * 2 ^ (packLog a.steps - 5) = _
  rw [show packLog a.steps - 4 = packLog a.steps - 5 + 1 by omega, Nat.pow_succ, Nat.mul_comm]

omit [Host] in
/-- The test of the shape's size. -/
theorem smP_eval [Kraken.Labels] {m : MachineData} {ret : BitVec 64} (h : WordAt m.dmem (lf m0 1392) 8 (packLog a.steps + 4)) (h51 : packLog a.steps ≤ 51) : smP.eval (sE m (a.call rt S m0) [] [] [] ret) = decide (packLog a.steps < 6) := by
  have hw4 := word_low4 h (by omega)
  rw [show lf m0 1392 = (a.call rt S m0).l + BitVec.ofNat 64 1408 from (lf_eq (a.call rt S m0) 1392).trans (congrArg (fun n ↦ (a.call rt S m0).l + BitVec.ofNat 64 n) (by decide : 1392 + 16 = 1408))] at hw4
  have e : (Sym.load 0 1408 4).eval (sE m (a.call rt S m0) [] [] [] ret) = BitVec.ofNat 64 (packLog a.steps + 4) := eval_load (r := 0) (off := 1408) hw4
  show BitVec.ult (NativeRustcX64.Sym.low .W32 ((Sym.load 0 1408 4).eval _)) (NativeRustcX64.Sym.low .W32 (BitVec.ofNat 64 10)) = _
  rw [e, BitVec.ult, Round.low_nat (.inl ⟨rfl, by omega⟩), Round.low_nat (.inl ⟨rfl, by decide⟩)]
  exact decide_eq_decide.mpr (by omega)

omit [Host] in
/-- `n - 6`, as the code adds it. -/
theorem less6 {n : Nat} (h : 6 ≤ n) : BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551610 = BitVec.ofNat 64 (n - 6) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 6 + BitVec.ofNat 64 18446744073709551610 = 0#64 by decide, BitVec.add_zero]

omit [Host] in
/-- A word of the frame at the machine's offset, as `FW` has it. -/
theorem fwD [Kraken.Labels] {c : LCall} {m : MachineData} {o o' v : Nat} (h : WordAt m.dmem (c.l + BitVec.ofNat 64 o') 8 v) (e : o' = o + 16) : FW c.m0 m o v := by
  subst e; exact fw_of h

/-- **The table's point, and `eq_table` of it** (`4951` to `4983`). -/
theorem PadsAt.point (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) (hs : a.pads.2 = 9600) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc)
    (hSe : Fits (a.call rt S m0) (frameSize + stackFor (firstPt a).length Sc)) (H : PadsAt k rt S a d m0 lines P x sp pf pv B V C w st)
    (cont : ∀ st' lines' σ' eb padsW, AtL k (a.call rt S m0) lines' (ptBl a P B V C w eb) sp pf pv σ' 4983 st' → PtHeld a d m0 P B V C x w eb padsW st'.data → reg st'.data .rbx = BitVec.ofNat 64 (firstL a).m → reg st'.data .r15 = lf m0 1248 → Goes k s0 M st') :
    Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  obtain ⟨padsIn, hpw, hrw⟩ := H.rows
  have h5 := N.low
  have h51 := N.high
  have hlen : a.claim.point.length = packLog a.steps + 1 := N.point
  have hm := firstL_m (a := a) h5
  have hm47 : (firstL a).m < 2 ^ 64 := by rw [hm]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hpz : ∀ {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (o o' : Nat), o' = o + 16 → (Sym.ptr 0 (.ofNat o')).eval (sE m (a.call rt S m0) fx w r ret) = lf m0 o := fun o o' h ↦ h ▸ (ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm
  have hk : ∀ b ∈ (a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C, KeptB (a.call rt S m0) ((w, 384) :: mBl a P B V C) b := fun b h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ pads_kept (c := a.call rt S m0)) fun h ↦ .inl h
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine walkO hp he A 4983 (fx := []) [] [] (nw := 0) qpRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial trivial trivial fun T hT s1 W1 b1 E1 ↦ ?_
  have f56 := fe' (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 4983)).toBitVec) (c := a.call rt S m0) H.core.held.sk.nRest
  have f80 := fe' (fx := []) (w := []) (r := []) (ret := (Host.addrOf (k + 4983)).toBitVec) (c := a.call rt S m0) H.core.m
  have c10 := smP_eval (rt := rt) (S := S) (ret := (Host.addrOf (k + 4983)).toBitVec) H.core.held.sizes.nLog h51
  have key : ∀ b : Bool, T = toP1 b → Goes k s0 M s1 := by
    rintro b rfl
    have hb : decide (packLog a.steps < 6) = b := c10.symm.trans (W1.conds (smP, b) (by simp [toP1]))
    have E1 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16), (1800, 1824), (1544, 1560), (1872, 1880), (1136, 1144)] st.data.dmem s1.data.dmem := E1 _ fun b h ↦ ⟨hk b h, nil_ob⟩
    have A1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
    have hpow6 : ¬packLog a.steps < 6 → 4 ≤ (firstL a).m := fun h ↦ by rw [hm]; exact (by decide : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨e, he6, hel, hpt, hsi, hdx⟩ : ∃ e, e ≤ 6 ∧ e < a.claim.point.length ∧ firstPt a = a.claim.point.drop e ∧ reg s1.data .rsi = a.pb.1 + BitVec.ofNat 64 (24 * e) ∧ reg s1.data .rdx = BitVec.ofNat 64 (a.claim.point.length - e) := by
      have rsi := W1.regs (.rsi, _) (List.mem_cons_self ..)
      have rdx := W1.regs (.rdx, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases b
      · rw [decide_eq_false_iff_not] at hb
        refine ⟨6, by decide, by omega, ?_, rsi.trans ((ev_add _ _).trans (congrArg₂ (· + ·) (fe (c := a.call rt S m0) H.core.held.sk.words1.point) (congrArg (BitVec.ofNat 64) (by decide : 144 = 24 * 6)))), rdx.trans ((ev_add _ _).trans ?_)⟩
        · unfold firstPt
          rw [ite_eq_left (Nat.min_eq_right (hpow6 hb)), List.drop_drop]
        · rw [fe' (c := a.call rt S m0) H.core.held.sk.words1.nPoint]
          exact less6 (by omega)
      · rw [decide_eq_true_eq] at hb
        refine ⟨5, by decide, by omega, ?_, rsi.trans ((fe (c := a.call rt S m0) H.core.held.sk.restPtr).trans (congrArg (fun n ↦ a.pb.1 + BitVec.ofNat 64 n) (by decide : 120 = 24 * 5))), rdx.trans f56⟩
        unfold firstPt
        have : (firstL a).m = 2 := by rw [hm, show packLog a.steps - 4 = 1 by omega]; rfl
        rw [this, ite_eq_right (by decide)]
    have hx : (firstPt a).length = a.claim.point.length - e := by rw [hpt, List.length_drop]
    obtain ⟨-, c2, c3, c4⟩ := A1.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
    have hsub : ∀ q, InRange (a.pb.1 + BitVec.ofNat 64 (24 * e)) (24 * (firstPt a).length) q → ClB (a.call rt S m0) q := fun q hq ↦ c4 q (inRange_sub (p := a.pb.1) (o := 24 * e) hq (by rw [hx]; omega))
    have hw : NoWrap (a.pb.1 + BitVec.ofNat 64 (24 * e)) (24 * (firstPt a).length) := by
      unfold NoWrap at c2 ⊢
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega
    refine Goes.ofL (A := fun s2 ↦ ∃ σ2 l' eb, AtL k (a.call rt S m0) l' (ptBl a P B V C w eb) sp pf pv σ2 4983 s2 ∧ (∀ r, calleeSaved r = true → reg s2.data r = reg s1.data r) ∧
        Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16), (1264, 1288)] s1.data.dmem s2.data.dmem ∧ FW m0 s2.data 1248 (2 ^ (firstPt a).length) ∧ FW m0 s2.data 1256 eb.toNat ∧ FW m0 s2.data 1264 (2 ^ (firstPt a).length) ∧
        ∀ i < 2 ^ (firstPt a).length, ElemAt s2.data.dmem (eb + BitVec.ofNat 64 (24 * i)) ((eqTable (firstPt a)).getD i 0)) ?_ ?_
    · refine A1.eqTable heq hSc he (.refl _) (i := 4982) call_4982 (xs := firstPt a) (by rw [hx]; omega) hSe (o := 1264) ((W1.regs (.rdi, .ptr 0 1264) (by simp [toP1])).trans (ev_ptr0 (c := a.call rt S m0) 1264)) (by decide) (by decide) hsi (by rw [hx]; exact hdx)
        (A1.run.rs_area he A1.rsp A1.df hSe hw fun q hq ↦ clb_rs (hsub q hq)) ((he.clb_frame (o := 1264) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega) (fun i hi ↦ ?_) fun s2 σ2 l2 eb A2 K2 w0 w8 w16 hE _ _ _ ↦ ?_
      · have hi' : e + i < a.claim.point.length := by omega
        have := c3 (e + i) hi'
        rw [show (firstPt a)[i] = a.claim.point[e + i] by simp only [hpt, List.getElem_drop], Prove.add_add_ofNat, ← Nat.mul_add]
        exact this
      · have E2 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16), (1264, 1288)] s1.data.dmem s2.data.dmem := K2.lst.eff fun q hq y hy ↦ by
          have hk' := hk q hq
          have hsh : ¬(a.call rt S m0).X.Shared lines s1.data.dmem y := hk'.elim (fun h ↦ (A1.run.blOff q h y hy).1) fun h ↦ A1.run.stackX y (.inr (.inr (.inr ⟨q, h, hy⟩)))
          exact ⟨hk'.keep he A1.run hy, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩
        refine .done _ (.inl ⟨σ2, l2, eb, A2, K2.regs, E2, fwD (c := a.call rt S m0) w0 (by decide), fwD (c := a.call rt S m0) w8 (by decide), fwD (c := a.call rt S m0) w16 (by decide), fun j hj ↦ ?_⟩)
        obtain ⟨b0, b1, b2⟩ := hE j hj
        rw [ProverAsm.Mle.eqTable_getD _ hj]
        exact ⟨Round.word_kw b0, Round.word_kw b1, Round.word_kw b2⟩
    rintro s2 ⟨σ2, l', eb, A2, sv2, E2, w0, w8, w16, hE⟩
    have E12 := (E1.mono (fun _ h ↦ h) (W' := [(0, 16), (1800, 1824), (1544, 1560), (1872, 1880), (1136, 1144), (1264, 1288)]) (by decide)).trans (E2.mono (fun _ h ↦ h) (by decide))
    have k2 : ∀ {o v : Nat}, offR [(o, o + 8)] [(0, 16), (1264, 1288)] = true → FW m0 s1.data o v → FW m0 s2.data o v := fun ho h ↦ fwSame (E2.fr ho) (by simp [inR]) h
    have wp : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ (toP1 b).words → v.eval (oE st.data (a.call rt S m0) [] [] [] (k + 4983)) = y → FW m0 s1.data o y.toNat := fun hv he' ↦ fw_of (c := a.call rt S m0) (W1.fw hv he')
    have wn : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ (toP1 b).words → v.eval (oE st.data (a.call rt S m0) [] [] [] (k + 4983)) = BitVec.ofNat 64 y → y < 2 ^ 64 → FW m0 s1.data o y := fun {o v y} hv he' hy ↦ by
      have := wp hv he'
      rwa [nat64 hy] at this
    have hhp := E12.blk (b := (a.pads.1, 8 * a.pads.2)) (List.mem_cons_self ..)
    have hlv : (firstL a).live < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.core.words.live
    refine cont s2 l' σ2 eb _ A2 ⟨H.core.eff E12 (by decide) sub, fun z hz ↦ ⟨(hrw z hz).1, fun j hj ↦ wordSame hhp ((hrw z hz).2 j hj) fun i hi ↦ by
        rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
        exact inRange_of_lt _ (show 38400 * z + (8 * j + i) < 8 * a.pads.2 by omega)⟩, ⟨padsIn, hpw, rfl⟩,
      ⟨k2 (by decide) (wn (v := fL 800) (by simp [toP1]) (by rw [hm]; exact f80) hm47), k2 (by decide) (wn (v := fL 288) (by simp [toP1]) (fe' (c := a.call rt S m0) H.core.words.live) hlv),
        k2 (by decide) (wn (v := fL 480) (by simp [toP1]) (fe' (c := a.call rt S m0) H.core.segs') (by decide))⟩,
      k2 (by decide) (wn (v := grpS) (by simp [toP1]) ?_ (by omega)), ⟨k2 (by decide) (wp (v := .ptr 0 1048) (by simp [toP1]) (hpz 1032 1048 (by decide))), k2 (by decide) (wp (v := .ptr 0 1104) (by simp [toP1]) (hpz 1088 1104 (by decide)))⟩, k2 (by decide) (wp (v := .ptr 0 1480) (by simp [toP1]) (hpz 1464 1480 (by decide))), ⟨w0, w8, w16⟩, hE⟩
      ((sv2 .rbx rfl).trans ((W1.regs (.rbx, fL 800) (by simp [toP1])).trans (by rw [hm]; exact f80))) ((sv2 .r15 rfl).trans ((W1.regs (.r15, .ptr 0 1264) (by simp [toP1])).trans (hpz 1248 1264 (by decide))))
    rw [← hm] at f80
    refine (nv_ite (nv_lt f80 (nv_lit 4) hm47 (by decide)) f80 (nv_lit 4)).trans ?_
    split
    · rw [Nat.min_eq_left (by omega)]
    · rw [Nat.min_eq_right (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with e | e | rfl
  · exact key true e
  · exact key false e
  · have := W1.conds (.cmp .eq .W64 (fL 1056) (.lit 0), true) (by simp [toP1'])
    have this := (nv_eq f56 (nv_lit 0) (by omega) (by decide)).symm.trans this
    rw [decide_eq_true_eq] at this
    omega

/-- **The numbers of the tasks and of the groups** (`4983` to `5011` or `5016`). -/
theorem PtHeld.tasks (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (h5 : 5 ≤ packLog a.steps) (hs : a.pads.2 = 9600) (A : AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ 4983 st)
    (H : PtHeld a d m0 P B V C x w eb padsW st.data) (rbx : reg st.data .rbx = BitVec.ofNat 64 (firstL a).m) (r15 : reg st.data .r15 = lf m0 1248)
    (cont : ∀ st' (b : Bool), AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ (if b then 5016 else 5011) st' → PtHeld a d m0 P B V C x w eb padsW st'.data → reg st'.data .rdi = BitVec.ofNat 64 (firstTasks a) → reg st'.data .rax = BitVec.ofNat 64 (firstGroups a) →
      reg st'.data .rcx = BitVec.ofNat 64 (firstL a).live → reg st'.data .r15 = lf m0 1248 → Goes k s0 M st') : Goes k s0 M st := by
  have hk : ∀ b ∈ ptK a P B V C w eb, KeptB (a.call rt S m0) (ptBl a P B V C w eb) b := fun b h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ pads_kept (c := a.call rt S m0)) fun h ↦ .inl h
  have hm64 : (firstL a).m < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.layout.1
  have hl62 : (firstL a).live < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.layout.2.1
  have hev : (firstL a).live % 2 = 0 := Nat.mul_mod_right _ _
  have hmp : 0 < (firstL a).m := by rw [firstL_m h5]; exact Nat.two_pow_pos _
  have hm2 : 2 ≤ (firstL a).m := by show 2 ≤ 2 * 2 ^ (packLog a.steps - 5); have := Nat.two_pow_pos (packLog a.steps - 5); omega
  unfold firstTasks firstGroups at cont
  have hG := H.group
  have hL := H.layout.2.1
  generalize hD : firstL a = D at cont hm64 hl62 hev hmp hm2 rbx hG hL
  set g := min D.m 4 with hg
  have hg0 : 2 ≤ g := by omega
  have hg4 : g ≤ 4 := Nat.min_le_right _ _
  have size : ∀ {b : Bool} {u v : Nat}, u < 2 ^ 64 → v < 2 ^ 64 → decide (BinOp.apply .shr .W64 (BitVec.ofNat 64 u ||| BitVec.ofNat 64 v) (BitVec.ofNat 64 32) = 0#64) = b →
      (if b then Width.W32 else .W64) = .W32 ∧ u < 2 ^ 32 ∧ v < 2 ^ 32 ∨ (if b then Width.W32 else .W64) = .W64 ∧ u < 2 ^ 64 ∧ v < 2 ^ 64 := fun {b u v} hu hv hb ↦ by
    cases b
    · exact .inr ⟨rfl, hu, hv⟩
    · rw [decide_eq_true_eq, shr32] at hb
      exact .inl ⟨rfl, or_shr hu hv hb⟩
  have f1 : (fL 1792).eval (oE st.data (a.call rt S m0) [] [] [] (k + 0)) = BitVec.ofNat 64 D.live := fe' (c := a.call rt S m0) hL
  have f2 : (fL 1120).eval (oE st.data (a.call rt S m0) [] [] [] (k + 0)) = BitVec.ofNat 64 g := fe' (c := a.call rt S m0) hG
  refine walk0 hp he A 0 (fx := []) qaRun' (by decide) fun T hT s1 W1 b1 E1 ↦ ?_
  have main : ∀ b0 : Bool, T = toLA b0 → Goes k s0 M s1 := by
    rintro b0 rfl
    have c1 : decide (BinOp.apply .shr .W64 ((fL 1792).eval _ ||| (fL 1120).eval _) (BitVec.ofNat 64 32) = 0#64) = b0 := W1.conds (smC (fL 1792) (fL 1120), b0) (by simp [toLA])
    rw [f1, f2] at c1
    have sz1 := size hl62 (by omega) c1
    have a1 : reg s1.data .rax = BitVec.ofNat 64 D.live := by
      refine (W1.regs (.rax, if b0 then .un .trunc .W32 (fL 1792) else fL 1792) (by simp [toLA])).trans ?_
      cases b0
      · exact f1
      · show UnOp.trunc.apply .W32 ((fL 1792).eval _) = _
        rw [f1]
        exact trunc32 (sz1.elim (·.2.1) fun h ↦ by simp at h)
    have H1 := H.eff hs (E1 (ptK a P B V C w eb) hk) (by cases b0 <;> decide)
    have A1 : AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ (if b0 then 4998 else 4993) s1 := ⟨b1, W1.stop⟩
    refine (Goes.of (A1.divN hp he sz1 (r := .rsi) (by cases b0; exacts [qd64.1, qd32.1]) (by omega) a1 (W1.regs (.rdx, .lit 0) (by simp [toLA])) ((W1.regs (.rsi, fL 1120) (by simp [toLA])).trans f2))).bind fun s2 ⟨A2, m2, a2, d2, r2⟩ ↦ ?_
    have H2 := H1.eff (m' := s2.data) (rt := rt) (S := S) (W := [(0, 16)]) hs (fun q _ ↦ m2 q) (by decide)
    have b2 : reg s2.data .rbx = BitVec.ofNat 64 D.m := (r2 .rbx (by decide) (by decide)).trans ((W1.regs (.rbx, .reg .rbx) (by simp [toLA])).trans rbx)
    have si2 : reg s2.data .rsi = BitVec.ofNat 64 g := (r2 .rsi (by decide) (by decide)).trans ((W1.regs (.rsi, fL 1120) (by simp [toLA])).trans f2)
    have cx2 : reg s2.data .rcx = BitVec.ofNat 64 D.live := (r2 .rcx (by decide) (by decide)).trans ((W1.regs (.rcx, fL 1792) (by simp [toLA])).trans f1)
    have r152 : reg s2.data .r15 = lf m0 1248 := (r2 .r15 (by decide) (by decide)).trans ((W1.regs (.r15, .reg .r15) (by simp [toLA])).trans r15)
    have A2' : AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ (if b0 then 4999 else 4994) s2 := ⟨A2.toBase, by rw [A2.pc]; cases b0 <;> rfl⟩
    refine walk0 hp he A2' 0 (fx := []) (qbRun' b0) (by cases b0 <;> decide) fun T hT2 s3 W3 b3 E3 ↦ ?_
    have main2 : ∀ b : Bool, T = toLB b → Goes k s0 M s3 := by
      rintro b rfl
      have c3 : decide (BinOp.apply .shr .W64 (reg s2.data .rbx ||| reg s2.data .rsi) (BitVec.ofNat 64 32) = 0#64) = b := W3.conds (smC (.reg .rbx) (.reg .rsi), b) (by simp [toLB])
      rw [b2, si2] at c3
      have sz3 := size hm64 (by omega) c3
      have H3 := H2.eff hs (E3 (ptK a P B V C w eb) hk) (by cases b0 <;> cases b <;> decide)
      have a3 : reg s3.data .rax = BitVec.ofNat 64 D.m := by
        refine (W3.regs (.rax, if b then .un .trunc .W32 (.reg .rbx) else .reg .rbx) (by simp [toLB])).trans ?_
        cases b
        · exact b2
        · show UnOp.trunc.apply .W32 (reg s2.data .rbx) = _
          rw [b2]
          exact trunc32 (sz3.elim (·.2.1) fun h ↦ by simp at h)
      have di3 : reg s3.data .rdi = BitVec.ofNat 64 ((D.live + g - 1) / g) := by
        refine (W3.regs (.rdi, .bin .add .W64 (.reg .rax) (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0))) (.lit 1) (.lit 0)))) (by simp [toLB])).trans ((ev_add _ _).trans ?_)
        show reg s2.data .rax + BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if (!decide (reg s2.data .rdx &&& reg s2.data .rdx = BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
        have hmod := Nat.mod_lt D.live (show 0 < g by omega)
        have hdm := Nat.div_add_mod D.live g
        rw [a2, d2, BitVec.and_self, decNat (by omega) (by decide)]
        by_cases h0 : D.live % g = 0
        · have : (D.live + g - 1) / g = D.live / g := by
            rw [Nat.div_eq_of_lt_le] <;> [skip; skip]
            · rw [Nat.mul_comm]; omega
            · rw [Nat.mul_comm, Nat.mul_succ]; omega
          rw [this, decide_eq_true h0]
          exact BitVec.add_zero _
        · have : (D.live + g - 1) / g = D.live / g + 1 := by
            rw [Nat.div_eq_of_lt_le] <;> [skip; skip]
            · rw [Nat.mul_comm, Nat.mul_succ]; omega
            · rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ]; omega
          rw [this, decide_eq_false h0, BitVec.ofNat_add]
          rfl
      have A3 : AtL k (a.call rt S m0) lines (ptBl a P B V C w eb) sp pf pv σ (if b then 5015 else 5010) s3 := ⟨b3, W3.stop⟩
      have k3 : ∀ r ∈ [Reg64.rcx, .rsi, .rbx, .r15], reg s3.data r = reg s2.data r := fun r hr ↦ W3.regs (r, .reg r) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
      refine (Goes.of (A3.divN hp he sz3 (r := .rsi) (by cases b; exacts [qd64.2, qd32.2]) (by omega) a3 (W3.regs (.rdx, .lit 0) (by simp [toLB])) ((k3 _ (by simp)).trans si2))).bind fun s4 ⟨A4, m4, a4, _, r4⟩ ↦ ?_
      exact cont s4 b ⟨A4.toBase, by rw [A4.pc]; cases b <;> rfl⟩ (H3.eff (m' := s4.data) (rt := rt) (S := S) (W := [(0, 16)]) hs (fun q _ ↦ m4 q) (by decide)) ((r4 _ (by decide) (by decide)).trans di3) a4
        ((r4 _ (by decide) (by decide)).trans ((k3 _ (by simp)).trans cx2)) ((r4 _ (by decide) (by decide)).trans ((k3 _ (by simp)).trans r152))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT2
    exact hT2.elim (main2 true) (main2 false)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with e | e | rfl
  · exact main true e
  · exact main false e
  · have hc : decide ((fL 1120).eval (oE st.data (a.call rt S m0) [] [] [] (k + 0)) &&& (fL 1120).eval (oE st.data (a.call rt S m0) [] [] [] (k + 0)) = BitVec.ofNat 64 0) = true := W1.conds (tzC 1120, true) (by simp)
    rw [f2, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at hc
    omega

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadsAt.point
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PtHeld.tasks
