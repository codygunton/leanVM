module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Cuts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.BindStep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Obj
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunRead
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Kit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Heavy

/-!
# The challenge goes on the list, and the next round's way (x86-64)

- `RoundCut.push`: from the return of `bind` (`6709`) to `TurnCut` (`6723`): the challenge is the last of those that the table does not have;
- `TurnCut.split`: to `.L569` (`6129`), where a quad and a coordinate that is not zero give the next round's values, or to `.L603` (`6735`), where a fold does.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF WRow TailStateW toE_toF)
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ToRound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- The frame's ranges that the facts but the table's speak of, without the number of the challenges that wait. -/
abbrev restR0 : List (Nat × Nat) := words0R ++ words1R ++ words3R ++ words4R ++ fieldR ++ roundR ++ [(1784, 1792), (1648, 1680), (1840, 1856), (1000, 1008), (1888, 1912)]

/-- The blocks of the facts, without the one of the challenges that wait. -/
def stayBl (P : Ptrs3) (n : Nat) : List Region := [(P.point, 24 * n), (P.basis, 147456), (P.toField, 147456), (P.polys, 38400), (P.eval, 442368), (P.split, 115200), (P.consts, 38400)]

/-- These and the scratch's two blocks. -/
def stayK (a : LayerArgs) (P : Ptrs3) : List Region := stayBl P a.claim.point.length ++ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)]

/-- At `6723`, where `L` challenges waited. -/
def toPU (L : Nat) : To where
  stop := .at 6723
  regs := [(.rbx, .lit L), (.rdx, .lit (L + 1)), (.rsi, .ptr 1 0), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  words := [(0, 712, .lit (L + 1)), (1, 24 * L, fL 1680), (1, 24 * L + 8, fL 1688), (1, 24 * L + 16, fL 1696)]
  fr := [(712, 720)]
  hp := [(1, [(24 * L, 24 * L + 24)])]

/-- The walk's known words: the list's length, its room, its address. -/
def puW (L : Nat) : List Write := [⟨0, 712, 8, .lit L⟩, ⟨0, 696, 8, .lit 2⟩, ⟨0, 704, 8, .ptr 1 0⟩]

/-- A state with the registers of `TurnCut`. -/
def toTR (j : Nat) (cs : List (SBool × Bool)) : To where
  stop := .at j
  regs := [(.rbx, .reg .rbx), (.rdx, .reg .rdx), (.rsi, .reg .rsi), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  conds := cs

/-- The next round has no coordinate. -/
abbrev ovC : SBool := .or (.cmp .ult .W64 (fL 152) (.reg .r14)) (.cmp .eq .W64 (fL 152) (.reg .r14))
/-- The coordinate's low limbs are zero, and its high one. -/
abbrev loC : SBool := .not (.cmp .eq .W64 (.bin .or .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 0))
abbrev hiC : SBool := .not (.cmp .eq .W64 (.load 1 16 8) (.lit 0))

/-- The coordinate's address. -/
abbrev coAl : List (Sym × Nat × Int) := [(.bin .add .W64 (.reg .r15) (.bin .mul .W64 (fL 96) (.lit 8)), 1, 0)]

/-- The places after the test of a quad's round. -/
abbrev spT : List To := [toTR 10474 [(ovC, true)], toTR 6129 [(loC, true)], toTR 6129 [(hiC, true)], toTR 6735 []]

end

public section

theorem puRun0 : ∃ lv, run code jumpTargets [6723] 6709 (sS [] [48] [] [] [] [] [] (puW 0) []) = some lv ∧ lv.all (fun lf ↦ [toPU 0].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem puRun1 : ∃ lv, run code jumpTargets [6723] 6709 (sS [] [48] [] [] [] [] [] (puW 1) []) = some lv ∧ lv.all (fun lf ↦ [toPU 1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem spRun0 : ∃ lv, run code jumpTargets [6735, 6129, 10474] 6723 (sS [] [] [] [] [] [] [] [⟨0, 720, 1, .lit 0⟩] []) = some lv ∧ lv.all (fun lf ↦ [toTR 6735 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem spRun1 : ∃ lv, run code jumpTargets [6735, 6129, 10474] 6723 (sS [] [] [24] [] coAl [] [] [⟨0, 720, 1, .lit 1⟩] []) = some lv ∧ lv.all (fun lf ↦ spT.any (·.ok lf)) = true := ranOk_get (by heavy_decide)

section
variable [Kraken.Labels] {a : LayerArgs} {m0 m m' : MachineData} {P : Ptrs3} {h : Bool} {x : LayerState} {bd bd' : List E} {tw : TailStateW} {padsW : Array WRow}

/-- **The facts but the table's, for another list of challenges that wait.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdRest.setB (H : RdRest a m0 P x bd m) (hd : Same (FrB m0 restR0) m.dmem m'.dmem) (ho : Same (BlB (stayBl P a.claim.point.length)) m.dmem m'.dmem)
    (h1 : FW m0 m' 696 bd'.length) (h2 : ElemsAt m'.dmem P.bound bd'.length fun i ↦ bd'.getD i 0) (h3 : bd'.length ≤ 2) : RdRest a m0 P x bd' m' := by
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ restR0) → Same (FrB m0 R) m.dmem m'.dmem := fun hR q hq ↦ hd q (hq.mem hR)
  have sb : ∀ {L : List Region}, (∀ b ∈ L, b ∈ stayBl P a.claim.point.length) → Same (BlB L) m.dmem m'.dmem := fun hL q ⟨b, hb, hq⟩ ↦ ho q ⟨b, hL b hb, hq⟩
  refine ⟨H.words0.congr (sf (by decide)), H.words1.congr (sf (by decide)), H.words3.congr H.lenX (sf (by decide)) fun q hq ↦ ho q ⟨_, List.mem_cons_self .., hq⟩,
    H.words4.congr (sf (by decide)), fwSame hd (by decide) H.span, H.field.congr (sf (by decide)) (sb ?_), H.roundOk.congr (sf (by decide)) (sb ?_),
    ⟨H.kappa.1.congr hd (by decide), fwSame hd (by decide) H.kappa.2⟩, H.value.congr hd (by decide), ⟨h1, h2⟩, H.lenX, h3, H.sizes⟩
  · intro b hb
    simp only [fieldBl, stayBl, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  · intro b hb
    simp only [roundBl, stayBl, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto

/-- The table's rows are in the scratch's first block. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.half_sub (H : RdHeld a m0 P h x bd tw padsW m) {q : BitVec 64} (hq : InRange (half a h).1 (38400 * tw.layout.len) q) : InRange a.table.1 (8 * a.table.2) q := by
  obtain ⟨h1, h2⟩ := H.rows_in
  obtain ⟨h3, h4⟩ := h2 h
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  rw [h3, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_at (show _ < 8 * a.table.2 by omega)

/-- **The facts for another list of challenges that wait**, from what a stretch keeps. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.setB {rt : Runtime} {S : Nat} (H : RdHeld a m0 P h x bd tw padsW m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (stayK a P) W m.dmem m'.dmem)
    (hW : offR (restR0 ++ tableR) W = true) (h1 : FW m0 m' 696 bd'.length) (h2 : ElemsAt m'.dmem P.bound bd'.length fun i ↦ bd'.getD i 0) (h3 : bd'.length ≤ 2) : RdHeld a m0 P h x bd' tw padsW m' := by
  have hd : Same (FrB m0 (restR0 ++ tableR)) m.dmem m'.dmem := E.fr hW
  refine ⟨H.toRdRest.setB (fun q hq ↦ hd q (hq.mem fun _ h ↦ List.mem_append_left _ h)) (E.bls fun b hb ↦ List.mem_append_left _ hb) h1 h2 h3,
    H.table.congr (fun q hq ↦ hd q (hq.mem fun _ h ↦ List.mem_append_right _ h)) (fun q hq ↦ ?_) fun q hq ↦ ?_⟩
  · exact E.blk (b := (a.table.1, 8 * a.table.2)) (by simp [stayK]) q (H.half_sub hq)
  · refine E.blk (b := (a.pads.1, 8 * a.pads.2)) (by simp [stayK]) q ?_
    show InRange a.pads.1 (8 * a.pads.2) q
    rw [H.sizes.2]
    exact hq

omit [Kraken.Labels] in
/-- The scratch's two blocks are the call's. -/
theorem scratch_rs {rt : Runtime} {S : Nat} {b : Region} (hb : b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)]) : b ∈ (a.call rt S m0).rs := by
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- The blocks that stay are the run's or the call's. -/
theorem stayK_kept {c : LCall} {rt : Runtime} {S : Nat} (hc : c = a.call rt S m0) {bl : List Region} (hbl : ∀ b ∈ P.blocks a.claim.point.length, b ∈ bl) : ∀ b ∈ stayK a P, KeptB c bl b := fun b hb ↦ by
  subst hc
  rcases List.mem_append.mp hb with hb | hb
  · refine .inl (hbl b ?_)
    simp only [stayBl, List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Ptrs3.blocks, Ptrs2.blocks, Ptrs1.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  · exact .inr (scratch_rs hb)

/-- A word of the frame, known to a walk. -/
theorem kn_fr {c : LCall} {fx : List Fx} {w r : List Region} {ret : BitVec 64} {o n : Nat} {v : BitVec 64} (hw : WordAt m.dmem (lf c.m0 o) n v.toNat) :
    ∀ i < n, m.dmem.get? ((sE m c fx w r ret).base 0 + BitVec.ofNat 64 (o + 16 + i)) = some (NativeRustcX64.Sym.byteOf v i) := fun i hi ↦ by
  rw [lf_eq] at hw
  refine Eq.trans ?_ ((WordAt.byte hw hi).trans ?_)
  · rw [BitVec.ofNat_add (o + 16), ← BitVec.add_assoc]; rfl
  · rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]

end

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d i k : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState}
  {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- Registers that a walk keeps. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.keptS {c : LCall} {bl : List Region} {T : To} {fx : List Fx} {w r : List Region} {ret : BitVec 64} {st st' : MachineState}
    (W : Went k c lines bl sp pf pv σ (sE st.data c fx w r ret) T st st') {r' : Reg64} (h : (r', Sym.reg r') ∈ T.regs) : reg st'.data r' = reg st.data r' := by
  have e := W.regs _ h
  simp only [Sym.eval] at e
  exact e

/-- A word that a walk wrote, by its region's address and its value. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Went.wordS {c : LCall} {bl : List Region} {env : Env} {T : To} {st st' : MachineState} (W : Went k c lines bl sp pf pv σ env T st st') {r o : Nat} {v : Sym}
    (h : (r, o, v) ∈ T.words) {b y : BitVec 64} (hb : env.base r = b) (hy : v.eval env = y) : WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 y.toNat := by
  have e := W.words _ h
  dsimp only at e
  rw [hb, hy] at e
  exact e

omit [Host] in
theorem getD_snoc {α : Type} {l : List α} {y z : α} {j : Nat} : (l ++ [y]).getD j z = if j < l.length then l.getD j z else if j = l.length then y else z := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · rename_i h; rw [List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega)]
    split
    · rename_i h'; rw [h', Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- **The challenge is pushed.** -/
theorem RoundCut.push (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (hz : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600) {st : MachineState}
    (H : RoundCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 6709)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6723) ∧ TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st'.data) st := by
  obtain ⟨H1, hc⟩ := RoundCut.held H hz
  have hb : (P.bound, 48) ∈ P.blocks a.claim.point.length := by simp [Ptrs3.blocks]
  have hbody := H.body.base
  have key : ∀ L, tw.bound.length = L → L ≤ 1 → (∃ lv, run code jumpTargets [6723] 6709 (sS [] [48] [] [] [] [] [] (puW L) []) = some lv ∧ lv.all (fun lf ↦ [toPU L].any (·.ok lf)) = true) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 6723) ∧ TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st'.data) st := by
    intro L hL hL1 hrun
    have hl' : (BitVec.ofNat 64 L).toNat = L := by rw [BitVec.toNat_ofNat]; omega
    refine hbody.walkS hp he hpc 0 (w := [(P.bound, 48)]) (r := []) hrun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩
      (fun b h' ↦ by obtain rfl := List.mem_singleton.mp h'; exact ⟨hbody.run.block_reg he hb, fun q hq ↦ .inr ⟨_, hb, hq⟩⟩) (fun _ h ↦ absurd h List.not_mem_nil)
      (List.pairwise_singleton ..) (fun _ _ _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial
      ⟨kn_fr (c := a.call rt S m0) (o := 696) (v := BitVec.ofNat 64 L) (by rw [hl']; exact hL ▸ H.bound.1), kn_fr (c := a.call rt S m0) (o := 680) (v := 2#64) H.words4.bound.1,
        kn_fr (c := a.call rt S m0) (o := 688) (v := (Sym.ptr 1 0).eval (sE st.data (a.call rt S m0) [] [(P.bound, 48)] [] (Host.addrOf (k + 0)).toBitVec))
          (by rw [show (Sym.ptr 1 0).eval (sE st.data (a.call rt S m0) [] [(P.bound, 48)] [] (Host.addrOf (k + 0)).toBitVec) = P.bound from BitVec.add_zero _]; exact H.words4.bound.2), trivial⟩ trivial fun T hT st' W p1 L1 ↦ ?_
    obtain rfl := List.mem_singleton.mp hT
    have hb1 : (sE st.data (a.call rt S m0) [] [(P.bound, 48)] [] (Host.addrOf (k + 0)).toBitVec).base 1 = P.bound := Env.base_eq (n := 48) rfl
    have hE : Eff (a.call rt S m0) (stayK a P) [(0, 16), (712, 720)] st.data.dmem st'.data.dmem := walk_eff he hbody.run L1 (stayK_kept rfl fun _ h ↦ h) fun y hy ↦ by
      obtain rfl := List.mem_singleton.mp hy
      refine ⟨(P.bound, 48), .inl hb, fun hin ↦ ?_, fun _ h ↦ h⟩
      have := H.range
      rcases List.mem_append.mp hin with hin | hin
      · simp only [stayBl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hin
        omega
      · exact (hbody.run.block_off he hb (inRange_of_lt P.bound (show 0 < 48 by decide))).2.2 ⟨(P.bound, 48), scratch_rs hin, inRange_of_lt P.bound (show 0 < 48 by decide)⟩
    obtain ⟨c0, c1, c2⟩ := H.challenge
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add] at c1
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lf_add] at c2
    have w0 := W.wordS (r := 1) (o := 24 * L) (v := fL 1680) (by simp [toPU]) hb1 (fl_eval64 (c := a.call rt S m0) (wordAt_of_kw c0))
    have w1 := W.wordS (r := 1) (o := 24 * L + 8) (v := fL 1688) (by simp [toPU]) hb1 (fl_eval64 (c := a.call rt S m0) (wordAt_of_kw c1))
    have w2 := W.wordS (r := 1) (o := 24 * L + 16) (v := fL 1696) (by simp [toPU]) hb1 (fl_eval64 (c := a.call rt S m0) (wordAt_of_kw c2))
    have wn := fw_of (c := a.call rt S m0) (o := 696) (W.wordS (r := 0) (o := 712) (v := .lit (L + 1)) (by simp [toPU]) (b := (a.call rt S m0).l) rfl (y := BitVec.ofNat 64 (L + 1)) rfl)
    have hnew : ElemAt st'.data.dmem (P.bound + BitVec.ofNat 64 (24 * L)) ch :=
      ⟨word_kw w0, by rw [BitVec.add_assoc, show BitVec.ofNat 64 (24 * L) + 8#64 = BitVec.ofNat 64 (24 * L + 8) from (BitVec.ofNat_add _ _).symm]; exact word_kw w1,
        by rw [BitVec.add_assoc, show BitVec.ofNat 64 (24 * L) + 16#64 = BitVec.ofNat 64 (24 * L + 16) from (BitVec.ofNat_add _ _).symm]; exact word_kw w2⟩
    have hold : Same (InRange P.bound (24 * L)) st.data.dmem st'.data.dmem := fun q hq ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      refine W.heap (1, [(24 * L, 24 * L + 24)]) (by simp [toPU]) P.bound 48 rfl j (by omega) fun ab hab hin ↦ ?_
      obtain rfl := List.mem_singleton.mp hab
      omega
    have hlen : (tw.bound ++ [ch]).length = L + 1 := by rw [List.length_append, hL]; rfl
    have hels : ElemsAt st'.data.dmem P.bound (tw.bound ++ [ch]).length fun i ↦ (tw.bound ++ [ch]).getD i 0 := fun j hj ↦ by
      rw [hlen] at hj
      show ElemAt _ _ ((tw.bound ++ [ch]).getD j 0)
      rw [getD_snoc, hL]
      by_cases hjL : j < L
      · rw [ite_eq_left hjL]
        exact elemSame hold (H.bound.2 j (by omega)) fun t ht ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_of_lt _ (by omega)
      · obtain rfl : j = L := by omega
        rw [ite_eq_right hjL, ite_eq_left rfl]
        exact hnew
    have kr : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st'.data r = reg st.data r := by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact W.keptS (by simp [toPU])
    have S1 : Same (FrB m0 (quadR ++ [(384, 392), (96, 104), (1680, 1704)])) st.data.dmem st'.data.dmem := hE.fr (c := a.call rt S m0) (by decide)
    refine .done _ ⟨W.stop, p1, H.range, H1.setB hE (by decide) ?_ hels (by rw [hlen]; omega), H.quad.congr fun q hq ↦ S1 q (hq.mem fun _ h ↦ List.mem_append_left _ h),
      ⟨(kr _ (by simp)).trans H.r12, fun q hq ↦ (kr _ (by simp)).trans (H.r13 q hq), (kr _ (by simp)).trans H.r14, (kr _ (by simp)).trans H.r15⟩,
      (W.regs (.rbx, .lit L) (by simp [toPU])).trans (by rw [hL]; rfl), (W.regs (.rdx, .lit (L + 1)) (by simp [toPU])).trans (by rw [hL]; rfl), (W.regs (.rsi, .ptr 1 0) (by simp [toPU])).trans ((BitVec.add_zero _).trans hb1),
      ⟨fwSame S1 (by decide) H.round.1, fwSame S1 (by decide) H.round.2⟩, H.challenge.congr S1 (by decide), hc, H.drive⟩
    rw [hlen]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at wn
    exact wn
  rcases Nat.lt_or_ge tw.bound.length 1 with h1 | h1
  · exact key 0 (by omega) (by decide) puRun0
  · exact key 1 (le_antisymm hc.bound_le h1) (by decide) puRun1

/-- `TurnCut` holds after a walk that keeps its registers and writes nothing. -/
theorem TurnCut.same {st st' : MachineState} (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data)
    (p : Base (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ 16 st'.data) (hE : Eff (a.call rt S m0) (stayK a P ++ [(P.bound, 48)]) [(0, 16)] st.data.dmem st'.data.dmem)
    (kr : ∀ r ∈ [Reg64.rbx, .rdx, .rsi, .r12, .r13, .r14, .r15], reg st'.data r = reg st.data r) : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st'.data := by
  have S1 : Same (FrB m0 (quadR ++ [(384, 392), (96, 104), (1680, 1704), (696, 704)])) st.data.dmem st'.data.dmem := hE.fr (c := a.call rt S m0) (by decide)
  have hB := hE.blk (b := (P.bound, 48)) (by simp)
  exact ⟨p, H.range, H.held.setB (W := [(0, 16)]) (hE.mono (fun _ h ↦ List.mem_append_left _ h) (by decide)) (by decide) (fwSame S1 (by decide) H.held.bound.1)
      (elemsSame hB H.held.bound.2 fun j hj ↦ inRange_of_lt _ (by have := H.held.lenB; omega)) H.held.lenB, H.quad.congr fun q hq ↦ S1 q (hq.mem fun _ h ↦ List.mem_append_left _ h),
    ⟨(kr _ (by simp)).trans H.regs.r12, fun q hq ↦ (kr _ (by simp)).trans (H.regs.r13 q hq), (kr _ (by simp)).trans H.regs.r14, (kr _ (by simp)).trans H.regs.r15⟩,
    (kr _ (by simp)).trans H.rbx, (kr _ (by simp)).trans H.rdx, (kr _ (by simp)).trans H.rsi, ⟨fwSame S1 (by decide) H.round.1, fwSame S1 (by decide) H.round.2⟩, H.challenge.congr S1 (by decide), H.core, H.drive⟩

/-- **By the quad or by a fold.** -/
theorem TurnCut.split (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) {st : MachineState} (H : TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 6723)) : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6129) ∧ (∃ q, tw.quad = some q) ∧ a.claim.point.getD (i + 1) 0 ≠ 0 ∨ st'.pc = Host.addrOf (k + 6735)) ∧
      TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ st'.data) st := by
  have hK : ∀ b ∈ stayK a P ++ [(P.bound, 48)], KeptB (a.call rt S m0) (P.blocks a.claim.point.length) b := fun b hb ↦ (List.mem_append.mp hb).elim (stayK_kept rfl (fun _ h ↦ h) b) fun hb ↦ by
    obtain rfl := List.mem_singleton.mp hb
    exact .inl (by simp [Ptrs3.blocks])
  cases hq : tw.quad with
  | none =>
    have hf := H.quad.flag
    rw [hq] at hf
    refine H.pt.walkS hp he hpc 0 (w := []) (r := []) spRun0 rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil)
      trivial trivial trivial ⟨kn_fr (c := a.call rt S m0) (o := 704) (n := 1) (v := 0#64) hf, trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
    obtain rfl := List.mem_singleton.mp hT
    refine .done _ ⟨.inr W.stop, TurnCut.same H p1 (walk_eff he H.pt.run L1 hK fun _ h ↦ absurd h List.not_mem_nil) fun r hr ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact W.keptS (by simp [toTR])
  | some q =>
    have hf := H.quad.flag
    rw [hq] at hf
    have hlt : i + 1 < a.claim.point.length := H.core.quadLt (by rw [hq]; rfl)
    have hN := he.point_lt
    have hN : 24 * a.claim.point.length ≤ 2 ^ 64 := hN
    obtain ⟨⟨e0, e1, e2⟩, hr⟩ := H.pt.run.pointAt he H.pt.rsp H.pt.df (i := i + 1) hlt
    set f := toF (a.claim.point.getD (i + 1) 0) with hfd
    set p := a.pb.1 + BitVec.ofNat 64 (24 * (i + 1)) with hpd
    have h1 : (fL 96).eval (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (3 * (i + 1)) := fl_eval (c := a.call rt S m0) H.round.2
    have h2 : (fL 152).eval (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 a.claim.point.length := fl_eval (c := a.call rt S m0) H.held.words1.nPoint
    have l0 : (Sym.load 1 0 8).eval (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = f.c0 := eval_load64 (r := 1) (off := 0) (by
      rw [show (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec).base 1 = p from Env.base_eq (n := 24) rfl]
      exact (BitVec.add_zero p).symm ▸ wordAt_of_kw e0)
    have l1 : (Sym.load 1 8 8).eval (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = f.c1 := eval_load64 (r := 1) (off := 8) (wordAt_of_kw e1)
    have l2 : (Sym.load 1 16 8).eval (sE st.data (a.call rt S m0) [] [] [(p, 24)] (Host.addrOf (k + 0)).toBitVec) = f.c2 := eval_load64 (r := 1) (off := 16) (wordAt_of_kw e2)
    refine H.pt.walkS hp he hpc 0 (w := []) (r := [(p, 24)]) spRun1 rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b h ↦ List.mem_singleton.mp h ▸ hr) .nil (fun _ h ↦ absurd h List.not_mem_nil)
      trivial ⟨?_, trivial⟩ trivial ⟨kn_fr (c := a.call rt S m0) (o := 704) (n := 1) (v := 1#64) hf, trivial⟩ trivial fun T hT s1 W p1 L1 ↦ ?_
    · show reg st.data .r15 + (fL 96).eval _ * 8#64 = Env.base _ 1 + BitVec.ofInt 64 0
      rw [h1, H.regs.r15, Env.base_eq (b := p) (n := 24) rfl, ← BitVec.ofNat_mul, hpd, show 3 * (i + 1) * 8 = 24 * (i + 1) by omega]
      exact (BitVec.add_zero _).symm
    have keep : ∀ {j : Nat} {cs : List (SBool × Bool)}, T = toTR j cs → p1 = p1 → TurnCut rt S a d i m0 lines P h x ch base tw ts padsW pads sp pf pv σ s1.data := fun hTe _ ↦ by
      subst hTe
      refine TurnCut.same H p1 (walk_eff he H.pt.run L1 hK fun _ h ↦ absurd h List.not_mem_nil) fun r hr ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact W.keptS (by simp [toTR])
    have hne : ∀ {v : F192}, f = v → v ≠ ⟨0, 0, 0⟩ → a.claim.point.getD (i + 1) 0 ≠ 0 := fun e hv e0 ↦ hv (by rw [← e, hfd, e0]; rfl)
    simp only [spT, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · have hc := W.conds (ovC, true) (List.mem_singleton_self _)
      have hc : (decide ((fL 152).eval _ < reg st.data .r14) || decide ((fL 152).eval _ = reg st.data .r14)) = true := hc
      rw [h2, H.regs.r14, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
      omega
    · have hc := W.conds (loC, true) (List.mem_singleton_self _)
      have hc : (!decide ((Sym.load 1 8 8).eval _ ||| (Sym.load 1 0 8).eval _ = BitVec.ofNat 64 0)) = true := hc
      rw [l0, l1] at hc
      refine .done _ ⟨.inl ⟨W.stop, ⟨q, rfl⟩, hne rfl fun e ↦ ?_⟩, keep rfl rfl⟩
      rw [e] at hc
      exact absurd hc (by decide)
    · have hc := W.conds (hiC, true) (List.mem_singleton_self _)
      have hc : (!decide ((Sym.load 1 16 8).eval _ = BitVec.ofNat 64 0)) = true := hc
      rw [l2] at hc
      refine .done _ ⟨.inl ⟨W.stop, ⟨q, rfl⟩, hne rfl fun e ↦ ?_⟩, keep rfl rfl⟩
      rw [e] at hc
      exact absurd hc (by decide)
    · exact .done _ ⟨.inr W.stop, keep rfl rfl⟩

end

#guard_axioms RoundCut.push
#guard_axioms TurnCut.split

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
