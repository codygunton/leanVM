module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadsWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PadCall
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NibRun
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SumModel
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Eval
import ProverAsm.Heavy

/-!
# The padding rows of the first table in `prove_layer` (x86-64)

- `PadCore`: what the code keeps from the sizes on (`4635`); `PadsAt`: before the table's point (`4951`), the padding rows being the model's;
- `PadLoop`: the rounds' loop (`4661`, or `4951` at its end); `PadLoop.turn`;
- `MapsAt.pads`: from `RowMaps` (`4604`) to the padding rows (`4951`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog layerView)
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Model.KeccakGkr.Callees (WRow zeroRow tablePadsW)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ProverX64V3Clmul.KeccakGkr.WitLayer (WitV WitAt WitFp blocksOf HasBlock)
open ProverX64V3Clmul.KeccakGkr.Layer.TablePass (mapRowM mapRow_eq)
open ProverX64V3Clmul.KeccakGkr.RowsSums (nv_lit nv_add nv_mul nv_mul' nv_shl nv_shr nv_lt nv_eq nv_not)
open ProverX64V3Clmul.Trace (eval_load)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- **What the code keeps from the sizes on.** -/
structure PadCore [Kraken.Labels] (a : LayerArgs) (d : Nat) (m0 : MachineData) (P : Ptrs2) (B V C : BitVec 64) (x : LayerState) (w : BitVec 64) (md : MachineData) : Prop where
  held : MHeld a d m0 P B V C x md
  m : FW m0 md 800 (2 ^ (packLog a.steps - 4))
  ptr : FW m0 md 432 w.toNat
  words : ImgWords a m0 md
  segs : FW m0 md 456 2
  segs' : FW m0 md 480 2
  rowMaps : FW m0 md 1032 (lf m0 49856).toNat
  one : WordAt md.dmem (lf m0 1464) 1 1
  tabs : ∀ t < 32, ∀ o < 24, ∀ i < 32, WordAt md.dmem (lf m0 49856 + BitVec.ofNat 64 (768 * t + 32 * o + i)) 1 (nibbleTable (firstMats x t o) i)

/-- The frame's ranges of `PadCore`. -/
abbrev pkR : List (Nat × Nat) := maR ++ [(480, 488), (1032, 1040), (1464, 1465), (49856, 74432)]

/-- The padding block's words of segment `z`. -/
def padBlk (a : LayerArgs) (d z : Nat) : ℕ → ℕ := (layerView a.witness).layer ((roundsOf a d).getD z 0) a.witness.written

/-- **The first `s` padding rows.** -/
def PadRows (a : LayerArgs) (d : Nat) (x : LayerState) (s : Nat) (dm : DataMem) : Prop :=
  ∀ z < s, ∀ i < 4800, WordAt dm (a.pads.1 + BitVec.ofNat 64 (38400 * z + 8 * i)) 8 (mapRowM (firstMats x) (padBlk a d z) 0 i)

/-- **The rounds' loop**, `s` of them done. -/
structure PadLoop [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w : BitVec 64) (i s : Nat) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((w, 384) :: mBl a P B V C) sp pf pv σ i st
  core : PadCore a d m0 P B V C x w st.data
  rounds : FW m0 st.data 736 P.rounds.toNat
  wit : FW m0 st.data 192 (reg m0 .rdx).toNat
  blocks : FW m0 st.data 256 a.witness.written
  segs : FW m0 st.data 512 2
  r15 : reg st.data .r15 = BitVec.ofNat 64 s
  rows : PadRows a d x s st.data.dmem

/-- **The padding rows are made** (`4951`). -/
structure PadsAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C w : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtL k (a.call rt S m0) lines ((w, 384) :: mBl a P B V C) sp pf pv σ 4951 st
  core : PadCore a d m0 P B V C x w st.data
  rows : ∃ padsIn, (∀ i, Words (3 * keccakBits) (padsIn.getD i zeroRow)) ∧ RowsAt st.data.dmem a.pads.1 (firstPads a d x padsIn) 2

end

public section

theorem PadCore.eff [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {B V C : BitVec 64} {x : LayerState} {w : BitVec 64} {rt : Runtime} {S : Nat} {K : List Region} {W : List (Nat × Nat)}
    (H : PadCore a d m0 P B V C x w m) (E : Eff (a.call rt S m0) K W m.dmem m'.dmem) (hW : offR pkR W = true) (hK : ∀ b ∈ mBl a P B V C, b ∈ K) : PadCore a d m0 P B V C x w m' := by
  have hd := E.fr hW
  have sf : ∀ {R : List (Nat × Nat)}, (∀ ab ∈ R, ab ∈ pkR) → offR R W = true := fun h2 ↦ List.all_eq_true.mpr fun ab hab ↦ List.all_eq_true.mp hW ab (h2 ab hab)
  have t : ∀ {o v : Nat}, inR pkR o 8 = true → FW m0 m o v → FW m0 m' o v := fun h1 h2 ↦ fwSame hd h1 h2
  have t1 : ∀ {o v : Nat}, (∃ ab ∈ pkR, ab.1 ≤ o ∧ o < ab.2) → WordAt m.dmem (lf m0 o) 1 v → WordAt m'.dmem (lf m0 o) 1 v := fun {o v} ⟨ab, h1, h2, h3⟩ h ↦ h.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hd _ ⟨ab, h1, _, h2, h3, rfl⟩
  refine ⟨H.held.eff E (sf fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) hK, t (by decide) H.m, t (by decide) H.ptr, ⟨t (by decide) H.words.live, t (by decide) H.words.top⟩, t (by decide) H.segs, t (by decide) H.segs', t (by decide) H.rowMaps,
    t1 ⟨(1464, 1465), by simp, by decide, by decide⟩ H.one, fun t' ht o ho i hi ↦ ?_⟩
  have e : ∀ {j : Nat}, lf m0 49856 + BitVec.ofNat 64 j = lf m0 (49856 + j) := fun {j} ↦ by
    rw [show lf m0 49856 = (a.call rt S m0).l + BitVec.ofNat 64 49872 from lf_eq (a.call rt S m0) 49856, show lf m0 (49856 + j) = (a.call rt S m0).l + BitVec.ofNat 64 (49856 + j + 16) from lf_eq (a.call rt S m0) _, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 49872 + j = 49856 + j + 16 by omega]
  have h := H.tabs t' ht o ho i hi
  rw [e] at h ⊢
  exact t1 ⟨(49856, 74432), by simp, by simp only; omega, by simp only; omega⟩ h

theorem PadRows.same {a : LayerArgs} {d : Nat} {x : LayerState} {s : Nat} {d1 d2 : DataMem} (H : PadRows a d x s d1) (hs : s ≤ 2) (h : Same (InRange a.pads.1 76800) d1 d2) : PadRows a d x s d2 := fun z hz i hi ↦
  (H z hz i hi).of_agree fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (inRange_of_lt _ (by omega))

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

/-- The scratch's block of padding rows, as a stretch keeps it. -/
theorem pads_kept : KeptB c bl (c.pdb.1, 8 * c.pdb.2) := KeptB.of_w (.inr (by simp [scratchBlocks]))

/-- It does not wrap around. -/
theorem pads_nw (he : LEntry c) : NoWrap c.pdb.1 (8 * c.pdb.2) :=
  ((LRun.entry he).frame.2.2.1.2.2 _ (he.live _ (List.mem_append_left _ (show (c.pdb.1, 8 * c.pdb.2) ∈ _ by simp [scratchBlocks])))).2.1

/-- Its end is none of the return address's bytes. -/
theorem pads_end (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) (h0 : 0 < c.pdb.2) (hr : rspOf m = c.l + 8#64) : Apart (c.pdb.1 + BitVec.ofNat 64 (8 * c.pdb.2)) 0 (rspOf m) 8 := by
  obtain ⟨-, -, l3, l4⟩ := he.l_ok
  have hl := (rspOf c.m0).isLt
  have hn := pads_nw he
  have h8 : NoWrap (c.l + BitVec.ofNat 64 8) 8 := ToSkip.fr_nw he (by decide)
  have h := apart_of_off h8 hn (by decide) (by omega) fun q h1 h2 ↦ ((pads_kept (bl := bl)).keep he R h2).2.2 (by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h1
    rw [Prove.add_add_ofNat]
    exact he.frameOk.1.frame_stack (show 8 + i < 74480 by omega))
  have e8 : (c.l + BitVec.ofNat 64 8).toNat = c.l.toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [show rspOf m = c.l + BitVec.ofNat 64 8 from hr]
  unfold Apart NoWrap at *
  rw [e8] at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hp := c.pdb.1.isLt
  omega

end

variable [Host] {k : Nat} {rt : Runtime} {S Si : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C w : BitVec 64}

/-- **A round's row.** -/
theorem PadLoop.turn (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (N : Nums (a.call rt S m0) (packLog a.steps) d) (hs : a.pads.2 = 9600) {kw : Nat}
    (hpw : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.WitnessLayer.code kw) {V' : WitV} (hV : WitAt (reg m0 .rdx) V' m0.dmem) (hR : ∀ p, WitFp (reg m0 .rdx) V' p → a.Rd p)
    (hB : ∀ r ≤ 24, HasBlock V' r a.witness.written ∧ ∀ i, blocksOf V' r a.witness.written i = (a.witness.layer r a.witness.written i).toBitVec) {s : Nat} (hs2 : s < 2)
    (H : PadLoop k rt S a d m0 lines P x sp pf pv B V C w 4661 s st) (cont : ∀ st', PadLoop k rt S a d m0 lines P x sp pf pv B V C w (if s = 1 then 4951 else 4661) (s + 1) st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have sb : ∀ b ∈ (w, 384) :: mBl a P B V C, KeptB (a.call rt S m0) ((w, 384) :: mBl a P B V C) b := fun _ h ↦ .inl h
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have sbP : ∀ b ∈ (a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C, KeptB (a.call rt S m0) ((w, 384) :: mBl a P B V C) b := fun b h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ pads_kept (c := a.call rt S m0)) fun h ↦ .inl h
  have hpb : 8 * a.pads.2 = 76800 := by rw [hs]
  have hrb : (P.rounds, 16) ∈ (w, 384) :: mBl a P B V C := by simp [mBl, Ptrs2.blocks, Ptrs1.blocks]
  have hpt : ∀ {m : MachineData} {fx : List Fx} {w r : List Region} {ret : BitVec 64} (n : Nat), (Sym.ptr 0 (n : Int)).eval (sE m (a.call rt S m0) fx w r ret) = (a.call rt S m0).l + BitVec.ofNat 64 n := fun n ↦ ev_ptr0 (c := a.call rt S m0) n
  have hT1 : ∀ s < 2, [toSC s].all (toOk 0 0 4668) = true := by decide
  have hT2 : ∀ s < 2, [toSD s].all (toOk 1 0 4679) = true := by decide
  have hT4 : ∀ s < 2, [toSF s].all (toOk 0 0 0) = true := by decide
  refine walkO hp he A 4668 (fx := []) [] [⟨(P.rounds, 16), 0, 16⟩] (nw := 0) (Ts := [toSC s]) (ranOk_get (List.all_eq_true.mp scAll s (List.mem_range.mpr hs2))) (by rw [Bool.and_eq_true]; exact ⟨rfl, hT1 s hs2⟩) rfl nil_ob
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inl hrb, (show 0 < 16 by decide), (show 0 + 16 ≤ 16 by decide)⟩) .nil nil_ob ⟨H.r15, trivial⟩ ⟨al_ok (b := P.rounds + BitVec.ofNat 64 0) (n := 16) rfl ((fe (c := a.call rt S m0) H.rounds).trans (BitVec.add_zero _).symm), trivial⟩
    trivial trivial trivial fun T hT s1 W1 b1 E1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16)] st.data.dmem s1.data.dmem := E1 _ fun b h ↦ ⟨sbP b h, nil_ob⟩
  have A1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  obtain ⟨hl2, hlist⟩ := H.core.held.sk.list
  have hr24 : (roundsOf a d).getD s 0 ≤ 24 := by
    rw [show roundsOf a d = [12 - d, 24 - d] from view_rounds N]
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact Nat.le_trans (Nat.sub_le _ _) (by decide)
    · exact Nat.sub_le _ _
  have hw64 : a.witness.written < 2 ^ 64 := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 H.blocks
  have rsi1 : (reg s1.data .rsi).toNat = (roundsOf a d).getD s 0 := by
    have e : reg s1.data .rsi = BitVec.ofNat 64 (BitVec.ofNat 64 ((roundsOf a d).getD s 0)).toNat := (W1.regs (.rsi, .load 1 (8 * s) 8) (by simp [toSC])).trans (eval_load (r := 1) (off := 8 * s) (env := oE st.data (a.call rt S m0) [] [] [⟨(P.rounds, 16), 0, 16⟩] (k + 4668)) (v := ((BitVec.ofNat 64 ((roundsOf a d).getD s 0))).toNat)
      (by rw [Env.base_eq (b := P.rounds + BitVec.ofNat 64 0) (n := 16) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hlist s hs2))
    rw [e, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have rdx1 : (reg s1.data .rdx).toNat = a.witness.written := by
    rw [W1.regs (.rdx, fL 256) (by simp [toSC]), fe' (c := a.call rt S m0) H.blocks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
  refine layerG he hpw A1 (V := V') hV hR N.rd ((W1.regs (.rdi, fL 192) (by simp [toSC])).trans (fe (c := a.call rt S m0) H.wit)) rsi1 rdx1 (hB _ hr24).1 fun s2 A2 sv2 E2 hblk hbn hbR ↦ ?_
  have E2 := E2 _ sbP
  have core2 := (H.core.eff E1 (by decide) sub).eff E2 (by decide) sub
  refine walkO hp he A2 4679 (fx := [.got "memset"]) [] [] (nw := 0) (Ts := [toSD s]) (ranOk_get (List.all_eq_true.mp sdAll s (List.mem_range.mpr hs2))) (by rw [Bool.and_eq_true]; exact ⟨by decide, hT2 s hs2⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨(sv2 .r15 rfl).trans (W1.regs (.r15, .lit s) (by simp [toSC])), trivial⟩ trivial trivial trivial trivial fun T hT s3 W3 b3 E3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16)] s2.data.dmem s3.data.dmem := E3 _ fun b h ↦ ⟨sbP b h, nil_ob⟩
  have A3 := W3.call he A2 (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  refine memsetG L he A3 (od := 11472) (n := 1024) ((W3.regs (.rdi, .ptr 0 11472) (by simp [toSD])).trans (hpt 11472)) (W3.regs (.rdx, .lit 1024) (by simp [toSD])) (by decide) (by decide) fun s4 A4 sv4 E4 ↦ ?_
  have E4 := E4 _ sbP
  refine walk0 hp he A4 0 (fx := []) seRun (by decide) fun T hT s5 W5 b5 E5 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E5 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16)] s4.data.dmem s5.data.dmem := E5 _ sbP
  have A5 : AtL k (a.call rt S m0) lines ((w, 384) :: mBl a P B V C) sp pf pv σ 4682 s5 := ⟨b5, W5.stop⟩
  have core5 := ((core2.eff E3 (by decide) sub).eff E4 (by decide) sub).eff E5 (by decide) sub
  have E25 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16), (11472, 12496)] s2.data.dmem s5.data.dmem := (((E3.mono (fun _ h ↦ h) (by decide)).trans E4).trans (E5.mono (fun _ h ↦ h) (by decide)))
  have rbx5 : reg s5.data .rbx = a.pads.1 + BitVec.ofNat 64 (38400 * s) := by
    have hpd := core2.held.sizes.pads.1
    refine (W5.regs (.rbx, .reg .rbx) (by simp [toSE, same])).trans ((sv4 .rbx rfl).trans ((W3.regs (.rbx, _) (List.mem_cons_self ..)).trans ?_))
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
    · exact (fe (c := a.call rt S m0) hpd).trans (BitVec.add_zero _).symm
    · exact (ev_add _ _).trans (congrArg (· + _) (fe (c := a.call rt S m0) hpd))
  have r125 : reg s5.data .r12 = (a.call rt S m0).l + BitVec.ofNat 64 49872 + 240#64 := by
    refine (W5.regs (.r12, .reg .r12) (by simp [toSE, same])).trans ((sv4 .r12 rfl).trans ((W3.regs (.r12, .bin .add .W64 (.lit 240) (fL 1032)) (by simp [toSD])).trans ((ev_add _ _).trans ?_)))
    rw [fe (c := a.call rt S m0) core2.rowMaps, show lf m0 49856 = (a.call rt S m0).l + BitVec.ofNat 64 49872 from lf_eq (a.call rt S m0) 49856, BitVec.add_comm]
    rfl
  have r135 : reg s5.data .r13 = reg s2.data .rax + 1984#64 := by
    refine (W5.regs (.r13, .bin .add .W64 (.lit 1984) (.reg .r13)) (by simp [toSE])).trans ((ev_add _ _).trans ?_)
    rw [show (Sym.reg .r13).eval _ = reg s4.data .r13 from rfl, sv4 .r13 rfl, W3.regs (.r13, .reg .rax) (by simp [toSD]), BitVec.add_comm]
    rfl
  have r155 : reg s5.data .r15 = BitVec.ofNat 64 (s + 1) := (W5.regs (.r15, .reg .r15) (by simp [toSE, same])).trans ((sv4 .r15 rfl).trans (W3.regs (.r15, .lit (s + 1)) (by simp [toSD])))
  have src5 : ∀ i < 12800, WordAt s5.data.dmem (reg s2.data .rax + BitVec.ofNat 64 (8 * i)) 8 (padBlk a d s i) := fun i hi ↦ by
    have h := hblk i hi
    rw [(hB _ hr24).2 i] at h
    refine h.of_agree fun j hj ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hq := hbR _ (inRange_of_lt (reg s2.data .rax) (show 8 * i + j < 102400 by omega))
    rw [A5.run.rd_get he hq (N.rd _ hq), A2.run.rd_get he hq (N.rd _ hq)]
  refine padRowG hp he A5 (D := a.pads.1 + BitVec.ofNat 64 (38400 * s)) hbn hbR N.rd hs2 rfl (by show 76800 ≤ 8 * a.pads.2; omega) src5 (ms := firstMats x)
    (fun t ht o ho i hi ↦ by rw [← show lf m0 49856 = (a.call rt S m0).l + BitVec.ofNat 64 49872 from lf_eq (a.call rt S m0) 49856]; exact core5.tabs t ht o ho i hi) rbx5 r125 (W5.regs (.rax, .lit 0) (by simp [toSE])) r135 fun s6 A6 sv6 E6 hrow ↦ ?_
  have hDin : ∀ q, InRange (a.pads.1 + BitVec.ofNat 64 (38400 * s)) 38400 q → InRange a.pads.1 (8 * a.pads.2) q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  have E6b : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16), (48, 144), (176, 208), (368, 432), (11472, 12496)] s5.data.dmem s6.data.dmem := E6 _ fun b hb q hq ↦ ⟨(sb b hb).keep he A5.run hq, fun h ↦
    (A5.run.block_off he hb hq).2.2 (out_rs (.inr ⟨(a.pads.1, 8 * a.pads.2), by simp [scratchBlocks, LayerArgs.call], hDin q h⟩))⟩
  have hnw : a.pads.1.toNat + 8 * a.pads.2 ≤ 2 ^ 64 := pads_nw he
  have E6z : ∀ z < s, Same (InRange (a.pads.1 + BitVec.ofNat 64 (38400 * z)) 38400) s5.data.dmem s6.data.dmem := fun z hz ↦ (E6 [(a.pads.1 + BitVec.ofNat 64 (38400 * z), 38400)] fun b hb q hq ↦ by
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [Prove.add_add_ofNat]
      exact (pads_kept (c := a.call rt S m0) (bl := (w, 384) :: mBl a P B V C)).keep he A5.run (inRange_of_lt _ (show 38400 * z + i < 8 * a.pads.2 by omega))
    · obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
      have e := congrArg BitVec.toNat e
      dsimp only at hi e
      rw [Prove.add_add_ofNat, Prove.add_add_ofNat, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e
      omega).blk (List.mem_singleton_self _)
  have core6 := core5.eff E6b (by decide) fun _ h ↦ List.mem_cons_of_mem _ h
  have E15 := (E1.trans E2).mono (K' := (a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) (W' := [(0, 16), (11472, 12496)]) (fun _ h ↦ h) (by decide) |>.trans E25
  have E16 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16), (48, 144), (176, 208), (368, 432), (11472, 12496)] st.data.dmem s6.data.dmem := (E15.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans E6b
  have rows6 : PadRows a d x (s + 1) s6.data.dmem := fun z hz i hi ↦ by
    by_cases h : z < s
    · have h1 := (H.rows.same (by omega) (by rw [← hpb]; exact E15.blk (List.mem_cons_self ..))) z h i hi
      refine h1.of_agree fun j hj ↦ ?_
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (a.pads.1 + _), ← BitVec.ofNat_add]
      exact E6z z h _ (inRange_of_lt _ (by omega))
    · obtain rfl : z = s := by omega
      have := hrow i hi
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have kp : ∀ {o v : Nat}, offR [(o, o + 8)] [(0, 16), (48, 144), (176, 208), (368, 432), (11472, 12496)] = true → FW m0 st.data o v → FW m0 s6.data o v := fun ho h ↦ fwSame (E16.fr ho) (by simp [inR]) h
  have w6 : FW m0 s6.data 512 2 := kp (by decide) H.segs
  refine walkO hp he A6 0 (fx := []) [] [] (nw := 0) (Ts := [toSF s]) (ranOk_get (List.all_eq_true.mp sfAll s (List.mem_range.mpr hs2))) (by rw [Bool.and_eq_true]; exact ⟨rfl, hT4 s hs2⟩) rfl nil_ob nil_ob .nil nil_ob
    ⟨(sv6 .r15 (by decide)).trans r155, trivial⟩ trivial trivial ⟨fbytes (c := a.call rt S m0) w6, trivial⟩ trivial fun T hT s7 W7 b7 E7 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E7 : Eff (a.call rt S m0) ((a.pads.1, 8 * a.pads.2) :: (w, 384) :: mBl a P B V C) [(0, 16)] s6.data.dmem s7.data.dmem := E7 _ fun b h ↦ ⟨sbP b h, nil_ob⟩
  have k7 : ∀ {o v : Nat}, offR [(o, o + 8)] [(0, 16)] = true → FW m0 s6.data o v → FW m0 s7.data o v := fun ho h ↦ fwSame (E7.fr ho) (by simp [inR]) h
  exact cont s7 ⟨⟨_, b7, W7.stop⟩, core6.eff E7 (by decide) sub, k7 (by decide) (kp (by decide) H.rounds), k7 (by decide) (kp (by decide) H.wit), k7 (by decide) (kp (by decide) H.blocks), k7 (by decide) w6,
    W7.regs (.r15, .lit (s + 1)) (by simp [toSF]), rows6.same (by omega) (by rw [← hpb]; exact E7.blk (List.mem_cons_self ..))⟩

/-- **The code's padding rows in the model**: the padding block's, or those that the scratch had. -/
theorem firstPads_get (N : Nums (a.call rt S m0) (packLog a.steps) d) (padsIn : Array WRow) {z : Nat} (hz : z < 2) :
    (firstPads a d x padsIn).getD z zeroRow = if a.witness.written < 2 ^ (packLog a.steps - 5) then mapRowM (firstMats x) (padBlk a d z) 0 else padsIn.getD z zeroRow := by
  have hr : (roundsOf a d).length = 2 := by rw [show roundsOf a d = [12 - d, 24 - d] from view_rounds N]; rfl
  have hn : (layerView a.witness).shape.nBlocks = 2 ^ (packLog a.steps - 5) := view_nBlocks N
  have hseg : (layerView a.witness).shape.segments = 2 := by
    unfold ProverAsm.Model.KeccakGkr.Layer.Shape.segments
    rw [show (layerView a.witness).shape.depth = 12 from N.depth]
  have hl : 2 ^ (layerView a.witness).shape.segLog = 2 := ProverAsm.Model.KeccakGkr.Layer.segLog_two hseg
  unfold firstPads tablePadsW
  rw [ProverAsm.Mle.getD_ofFn _ _ (show z < 2 ^ (layerView a.witness).shape.segLog by rw [hl]; exact hz)]
  simp only [hr, hz, ite_true, hn, show (layerView a.witness).written = a.witness.written from rfl]
  rfl

/-- **From `RowMaps` to the padding rows** (`4604` to `4951`). -/
theorem MapsAt.pads (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (L : Lib (a.call rt S m0) Si) (N : Nums (a.call rt S m0) (packLog a.steps) d) (hs : a.pads.2 = 9600) {kw : Nat}
    (hpw : NativeRustcX64.Placed ProverX64V3Clmul.KeccakGkr.WitnessLayer.code kw) {V' : WitV} (hV : WitAt (reg m0 .rdx) V' m0.dmem) (hR : ∀ p, WitFp (reg m0 .rdx) V' p → a.Rd p)
    (hB : a.witness.written < 2 ^ (packLog a.steps - 5) → ∀ r ≤ 24, HasBlock V' r a.witness.written ∧ ∀ i, blocksOf V' r a.witness.written i = (a.witness.layer r a.witness.written i).toBitVec)
    (H : MapsAt k rt S a d m0 lines P x sp pf pv B V C w st) (cont : ∀ st', PadsAt k rt S a d m0 lines P x sp pf pv B V C w st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have h5 := N.low
  have h51 := N.high
  have hw : a.witness.written ≤ 2 ^ (packLog a.steps - 5) := N.written
  have hq46 : 2 ^ (packLog a.steps - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)
  have hrows : nRows a = 4 * 2 ^ (packLog a.steps - 5) := by
    unfold nRows
    rw [show packLog a.steps - 3 = packLog a.steps - 5 + 2 by omega, Nat.pow_add, Nat.mul_comm]
  have hpb : 8 * a.pads.2 = 76800 := by rw [hs]
  have sb : ∀ b ∈ (w, 384) :: mBl a P B V C, KeptB (a.call rt S m0) ((w, 384) :: mBl a P B V C) b := fun _ h ↦ .inl h
  have sub : ∀ b ∈ mBl a P B V C, b ∈ (w, 384) :: mBl a P B V C := fun _ h ↦ List.mem_cons_of_mem _ h
  have sz := H.held.sizes
  refine walkO hp he A 4635 (fx := [.got "memset"]) [] [] (nw := 0) saRun (by decide) rfl nil_ob nil_ob .nil nil_ob trivial trivial trivial
    ⟨fbytes (c := a.call rt S m0) H.held.sk.nRounds, fbytes (c := a.call rt S m0) sz.seg, fbytes (c := a.call rt S m0) sz.pads.2, trivial⟩ trivial fun T hT s1 W1 b1 E1 ↦ ?_
  have eR : rowsS.eval (oE st.data (a.call rt S m0) [.got "memset"] [] [] (k + 4635)) = BitVec.ofNat 64 (a.witness.written * 9600 * 2 ^ 1) := nv_shl (nv_mul (fe' (c := a.call rt S m0) sz.written) 9600) (by decide)
  have eR' : rowsS'.eval (oE st.data (a.call rt S m0) [.got "memset"] [] [] (k + 4635)) = BitVec.ofNat 64 (9600 * (a.witness.written + a.witness.written)) := nv_mul' 9600 (nv_add (fe' (c := a.call rt S m0) sz.written) (fe' (c := a.call rt S m0) sz.written))
  have eT : (fL 816).eval (oE st.data (a.call rt S m0) [.got "memset"] [] [] (k + 4635)) = BitVec.ofNat 64 (4800 * nRows a) := fe' (c := a.call rt S m0) sz.table.2
  have hlong : longS.eval (oE st.data (a.call rt S m0) [.got "memset"] [] [] (k + 4635)) = false := by
    show ((SBool.not (.cmp .ult .W64 rowsS (fL 816))).eval _ && (SBool.not (.cmp .eq .W64 rowsS (fL 816))).eval _) = false
    rw [nv_not (nv_lt eR eT (by omega) (by omega)), nv_not (nv_eq eR eT (by omega) (by omega)), Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  rotate_left
  · have := W1.conds (longS, true) (by simp [toSA1])
    rw [hlong] at this
    cases this
  · have := W1.conds (.cmp .ult .W64 rowsS rowsS', true) (by simp [toSA2])
    rw [nv_lt eR eR' (by omega) (by omega), decide_eq_true_eq] at this
    omega
  · have := W1.conds (.cmp .eq .W64 rowsS rowsS', false) (by simp [toSA3])
    rw [nv_eq eR eR' (by omega) (by omega), decide_eq_false_iff_not] at this
    omega
  have E1 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) ((0, 16) :: toSA.fr) st.data.dmem s1.data.dmem := E1 _ fun b h ↦ ⟨sb b h, nil_ob⟩
  have A1 := W1.call he A (fun q ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) rfl rfl
  have rdi1 : reg s1.data .rdi = a.pads.1 + BitVec.ofNat 64 76800 := (W1.regs (.rdi, .bin .add .W64 (fL 464) (.lit 76800)) (by simp [toSA])).trans ((ev_add _ _).trans (congrArg (· + _) (fe (c := a.call rt S m0) sz.pads.1)))
  refine memset0 L he A1 (W1.regs (.rdx, .lit 0) (by simp [toSA])) (by
    have := pads_end he A1.run (show 0 < a.pads.2 by omega) A1.rsp
    rw [show (a.call rt S m0).pdb = a.pads from rfl, hpb] at this
    rw [rdi1]; exact this) fun s2 A2 sv2 E2 ↦ ?_
  have E2 := E2 _ sb
  have r122 : reg s2.data .r12 = lf m0 49856 := (sv2 .r12 rfl).trans ((W1.regs (.r12, .reg .r12) (by simp [toSA])).trans H.r12)
  have two1 : FW m0 s1.data 480 2 := by
    have : WordAt s1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 496) 8 (BitVec.ofNat 64 2).toNat := W1.fw (o := 496) (v := .lit 2) (by simp [toSA]) rfl
    show WordAt s1.data.dmem (lf m0 480) 8 2
    rw [show lf m0 480 = (a.call rt S m0).l + BitVec.ofNat 64 496 from lf_eq (a.call rt S m0) 480]
    exact this
  have E12 := (E1.mono (fun _ h ↦ h) (W' := (0, 16) :: toSA.fr) (by decide)).trans (E2.mono (fun _ h ↦ h) (by decide))
  have two2 : FW m0 s2.data 480 2 := fwSame (E2.fr (R := [(480, 488)]) (by decide)) (by decide) two1
  have held2 := H.held.eff E12 (by decide) sub
  obtain ⟨w64, -, w80⟩ := A2.run.wit_words he N
  refine A2.walkG hp he A2.pc 0 (fx := []) (w := []) (r := [((a.call rt S m0).wit, 88)]) sbRun (by decide) ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b hb ↦ List.mem_singleton.mp hb ▸ A2.run.wit_reg he N) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨(fe (c := a.call rt S m0) held2.sk.witness).trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨fbytes (c := a.call rt S m0) two2, fbytes (c := a.call rt S m0) held2.sizes.pads.2, trivial⟩ trivial fun T hT s3 W3 b3 L3 ↦ ?_
  have hTf : (0, 1048, Sym.reg .r12) ∈ T.words ∧ subW ((0, 16) :: T.fr) [(0, 16), (752, 760), (528, 536), (272, 280), (208, 216), (1048, 1056), (1480, 1481)] = true ∧
      (∀ S, T.more S = true → ProverX64V3Clmul.Runtime.wroteAt 0 1480 1 (.lit 1) S.mem = true) ∧ T.rsp = 16 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact ⟨List.mem_cons_self .., by decide, fun _ h ↦ h, rfl⟩
    · exact ⟨List.mem_cons_self .., by decide, fun _ h ↦ h, rfl⟩
  have E3 : Eff (a.call rt S m0) ((w, 384) :: mBl a P B V C) [(0, 16), (752, 760), (528, 536), (272, 280), (208, 216), (1048, 1056), (1480, 1481)] s2.data.dmem s3.data.dmem := (walk_eff he A2.run L3 sb fun _ h ↦ absurd h List.not_mem_nil).mono (fun _ h ↦ h) hTf.2.1
  have E13 := (E12.mono (fun _ h ↦ h) (W' := [(0, 16), (496, 504), (752, 760), (528, 536), (272, 280), (208, 216), (1048, 1056), (1480, 1481)]) (by decide)).trans (E3.mono (fun _ h ↦ h) (by decide))
  have kp : ∀ {o v : Nat}, offR [(o, o + 8)] [(0, 16), (496, 504), (752, 760), (528, 536), (272, 280), (208, 216), (1048, 1056), (1480, 1481)] = true → FW m0 st.data o v → FW m0 s3.data o v := fun ho h ↦ fwSame (E13.fr ho) (by simp [inR]) h
  have core3 : PadCore a d m0 P B V C x w s3.data := by
    refine ⟨H.held.eff E13 (by decide) sub, kp (by decide) H.m, kp (by decide) H.ptr, ⟨kp (by decide) H.words.live, kp (by decide) H.words.top⟩, kp (by decide) H.segs, fwSame (E3.fr (R := [(480, 488)]) (by decide)) (by decide) two2, ?_, ?_, fun t ht o ho i hi ↦ ?_⟩
    · have := W3.fw hTf.1 r122
      rwa [← lf_eq] at this
    · obtain ⟨S3, hm3, hmore⟩ := W3.raw
      have hb := hm3.bytesAt_write (r := 0) (b := (a.call rt S m0).l) (sz := 74480) rfl (show 1480 + 1 ≤ 74480 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get (hTf.2.2.1 S3 hmore))
      rw [show lf m0 1464 = (a.call rt S m0).l + BitVec.ofNat 64 1480 from lf_eq (a.call rt S m0) 1464]
      have h0 : s3.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 1480) = some 1 := by
        have := hb 0 (by simp)
        rw [BitVec.add_zero] at this
        exact this.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide))
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · obtain rfl : j = 0 := by omega
        rw [BitVec.add_zero, h0]; rfl
      · show ((List.range 1).map fun j ↦ ((s3.data.dmem.get? (_ + BitVec.ofNat 64 j)).getD 0).toNat * 256 ^ j).sum = _
        rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, BitVec.add_zero, h0]; rfl
    · refine (H.tabs t ht o ho i hi).of_agree fun j hj ↦ ?_
      rw [show lf m0 49856 = (a.call rt S m0).l + BitVec.ofNat 64 49872 from lf_eq (a.call rt S m0) 49856, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      refine E13.fbyte (by omega) fun ab hab ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have hnw : a.pads.1.toNat + 8 * a.pads.2 ≤ 2 ^ 64 := pads_nw he
  have hnz : ∀ z < 2, NoWrap (a.pads.1 + BitVec.ofNat 64 (38400 * z)) (8 * 4800) := fun z hz ↦ by
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have e80 : (Sym.load 1 80 8).eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 a.witness.written := eval_load (r := 1) (off := 80) w80
  have hfull : fullS.eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = decide (¬a.witness.written < 2 ^ (packLog a.steps + 4) / 2 ^ 9) := by
    have e64 : (Sym.load 1 64 1).eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 ((packLog a.steps + 4) % 256) := eval_load (r := 1) (off := 64) (word_low w64)
    have ez : (Sym.un (.zext .W8) .W32 (.load 1 64 1)).eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (packLog a.steps + 4) := by
      apply BitVec.eq_of_toNat_eq
      refine (ProverX64V3Clmul.KeccakGkr.ProveLayer.zext8_toNat _).trans ?_
      rw [e64, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hsh : ∀ p < 52, BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (p + 4)) = BitVec.ofNat 64 (2 ^ (p + 4)) := by decide +kernel
    have esh : (Sym.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.load 1 64 1))).eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (2 ^ (packLog a.steps + 4)) := by
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) ((Sym.un (.zext .W8) .W32 (.load 1 64 1)).eval _) = _
      rw [ez]; exact hsh _ (by omega)
    have hp4 : 2 ^ (packLog a.steps + 4) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    exact nv_not (nv_lt e80 (nv_shr esh hp4 (by decide)) (by omega) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp4))
  have h9 : 2 ^ (packLog a.steps + 4) / 2 ^ 9 = 2 ^ (packLog a.steps - 5) := by
    rw [show packLog a.steps + 4 = packLog a.steps - 5 + 9 by omega, Nat.pow_add]
    exact Nat.mul_div_cancel _ (by decide)
  rw [h9] at hfull
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · -- every block is written
    have hc := W3.conds (fullS, true) (by simp [toSB1])
    rw [hfull, decide_eq_true_eq] at hc
    let r : ℕ → WRow := fun z i ↦ wordOf s3.data.dmem (a.pads.1 + BitVec.ofNat 64 (38400 * z) + BitVec.ofNat 64 (8 * i)) 8
    refine cont s3 ⟨⟨_, b3, W3.stop⟩, core3, #[r 0, r 1], fun i j _ ↦ ?_, fun z hz ↦ ⟨hnz z hz, fun i hi ↦ ?_⟩⟩
    · rcases i with _ | _ | i
      · exact wordOf_lt_pow _ _ 8
      · exact wordOf_lt_pow _ _ 8
      · exact Nat.two_pow_pos 64
    · rw [firstPads_get N _ hz, ite_eq_right hc, show (#[r 0, r 1] : Array WRow).getD z zeroRow = r z by rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> rfl]
      refine ⟨fun j hj ↦ ?_, rfl⟩
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ((pads_kept (c := a.call rt S m0) (bl := (w, 384) :: mBl a P B V C)).keep he b3.run (inRange_of_lt _ (show 38400 * z + (8 * i + j) < 8 * a.pads.2 by omega))).1
  · have hc := W3.conds (fullS, false) (by simp [toSB2])
    rw [hfull, decide_eq_false_iff_not, Classical.not_not] at hc
    have wd : ∀ {o v : Nat} {y : Sym}, (0, o + 16, y) ∈ toSB2.words → v < 2 ^ 64 → y.eval (sE s2.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 v → FW m0 s3.data o v := fun h hv e ↦ by
      have := W3.fw h e
      rwa [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    have J0 : PadLoop k rt S a d m0 lines P x sp pf pv B V C w 4661 0 s3 := by
      refine ⟨⟨_, b3, W3.stop⟩, core3, wd (y := fL 1096) (by simp [toSB2]) (BitVec.isLt _) (fe' (c := a.call rt S m0) held2.sk.words0.rounds), wd (y := fL 1112) (by simp [toSB2]) (BitVec.isLt _) (fe' (c := a.call rt S m0) held2.sk.witness),
        wd (y := .load 1 80 8) (by simp [toSB2]) (by omega) e80, wd (y := .lit 2) (by simp [toSB2]) (by decide) rfl, W3.regs (.r15, .lit 0) (by simp [toSB2]), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    refine J0.turn hp he L N hs hpw hV hR (hB hc) (by decide) fun s4 J1 ↦ ?_
    refine PadLoop.turn hp he L N hs hpw hV hR (hB hc) (s := 1) (by decide) J1 fun s5 J2 ↦ ?_
    refine cont s5 ⟨J2.at_, J2.core, #[], fun i j _ ↦ by rw [show (#[] : Array WRow).getD i zeroRow = zeroRow from rfl]; exact Nat.two_pow_pos 64, fun z hz ↦ ⟨hnz z hz, fun i hi ↦ ?_⟩⟩
    rw [firstPads_get N _ hz, ite_eq_left hc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact J2.rows z hz i hi

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsAt.pads
