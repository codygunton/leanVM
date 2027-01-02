module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.MapsNum
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewSplit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Nums
import ProverAsm.Heavy

/-!
# `RowMaps::new` in `prove_layer`: from the built `Round` to the call of `eq_table` (x86-64)

- `LRun.scr_word`: the words of the caller's `Scratch`, along the run;
- `SizeHeld`: the sizes of the first table and the scratch's parts, in the frame;
- `RoundAt.sizes`: `3666` to `3711`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt scratchBlocks claimBlocks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.Trace (eval_load)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open Round

@[expose] public section

/-- **The sizes of the first table**, and the scratch's two buffers: `r` rows in all, in two segments. -/
structure SizeHeld (a : LayerArgs) (m0 : MachineData) (m : MachineData) : Prop where
  written : FW m0 m 640 a.witness.written
  table : FW m0 m 1040 a.table.1.toNat ∧ FW m0 m 816 (4800 * nRows a)
  rest : FW m0 m 656 (2400 * nRows a)
  seg : FW m0 m 784 1
  nLog : FW m0 m 1392 (packLog a.steps + 4)
  pads : FW m0 m 464 a.pads.1.toNat ∧ FW m0 m 416 9600

abbrev sizeR : List (Nat × Nat) := [(640, 648), (1040, 1048), (816, 824), (656, 664), (784, 792), (1392, 1400), (464, 472), (416, 424)]

/-- **At the call of `eq_table`** (`3711`), on the skip rounds' challenges. -/
structure SizesAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (a : LayerArgs) (d : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (x : LayerState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr)
    (B V C : BitVec 64) (st : MachineState) : Prop where
  at_ : ∃ σ, AtCall k (a.call rt S m0) lines ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) sp pf pv σ ProverX64V3Clmul.Field.MultilinearEqTable.entryLabel 3711 st
  rdi : reg st.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 49872
  rsi : reg st.data .rsi = P.point
  rdx : reg st.data .rdx = BitVec.ofNat 64 x.rs.length
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ (packLog a.steps - 4))
  sk : SkHeld a d m0 P x st.data
  new : NewHeld a m0 (p3 P B V C) x.s st.data
  sizes : SizeHeld a m0 st.data
  scratch : FW m0 st.data 1824 (reg m0 .rcx).toNat

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData}

omit [Kraken.Labels] in
theorem scr_mem : (c.scr, 48) ∈ c.rs := List.mem_cons_of_mem _ (List.mem_cons_self ..)

/-- **The caller's `Scratch` keeps its bytes** along the run. -/
theorem LRun.scr_same (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {q : BitVec 64} (hin : InRange c.scr 48 q) : m.dmem.get? q = c.m0.dmem.get? q := by
  have hrs : InRegions c.rs q := ⟨_, scr_mem, hin⟩
  obtain ⟨o1, -, o3, o4, o5, -⟩ := he.rsOff q hrs
  have hsh := he.shared q (.inr (.inr (.inr (.inl hrs))))
  have hm : (c.m0.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.KeccakGkr.Prove.eq_add_of_inRange hin
    exact (he.rsOk _ scr_mem).2 i hi
  have hap : ∀ b' ∈ (c.out, 456) :: scratchBlocks c.tb c.pdb, ¬InRange b'.1 b'.2 q := fun b' hb' hq' ↦ by
    have hmem' : b' ∈ c.rs := (List.mem_cons.mp hb').elim (fun e ↦ e ▸ List.mem_cons_self ..)
      fun hb' ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb')))
    have hA : Apart b'.1 b'.2 c.scr 48 := by
      have hp := he.rsApart
      unfold LCall.rs at hp
      simp only [List.cons_append, List.pairwise_cons] at hp
      obtain ⟨p1, p2, -⟩ := hp
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact p1 _ (List.mem_cons_self ..)
      · exact (p2 b' (List.mem_cons_of_mem _ (List.mem_append_left _ hb'))).symm
    exact apart_not (he.rsOk b' hmem').1 (he.rsOk _ scr_mem).1 hA hq' hin
  refine h.frame.get_eq o5 ?_ ?_ hm
  · rintro (h' | h' | ⟨b', hb', h'⟩ | h' | h')
    · exact o1 (scratch_ret h')
    · exact hap _ (List.mem_cons_self ..) h'
    · exact hap b' (List.mem_cons_of_mem _ hb') h'
    · exact o3 h'
    · exact hsh (.inl h')
  · rintro (h' | h')
    · exact hsh (oldLine_shared h')
    · exact o4 (block_blocks h')

theorem LRun.scr_word (he : LEntry c) (h : LRun c lines bl sp pf pv σ m) {o v : Nat} (ho : o + 8 ≤ 48) (hw : WordAt c.m0.dmem (c.scr + BitVec.ofNat 64 o) 8 v) : WordAt m.dmem (c.scr + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact LRun.scr_same he h (inRange_of_lt _ (by omega))

omit [Kraken.Labels] in
/-- The low byte of a word. -/
theorem word_low {dm : DataMem} {p : BitVec 64} {v : Nat} (h : WordAt dm p 8 v) : WordAt dm p 1 (v % 256) := by
  have h0 := WordAt.byte h (i := 0) (by decide)
  rw [BitVec.add_zero] at h0
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, h0]
    rfl
  · show ((List.range 1).map fun i ↦ ((dm.get? (p + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum = _
    rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, BitVec.add_zero, h0]
    simp

end

/-- `SkHeld` where the byte at `1392` is written again. -/
theorem SkHeld.toN [Kraken.Labels] {a : LayerArgs} {d : Nat} {m0 m m' : MachineData} {P : Ptrs2} {x : LayerState} (H : SkHeld a d m0 P x m)
    (hd : Same (FrB m0 (words0R ++ words1R ++ words3R ++ fieldR ++ [(1888, 1912), (1112, 1120), (1104, 1112), (1056, 1064), (1872, 1880)])) m.dmem m'.dmem) (hn : WordAt m'.dmem (lf m0 1392) 1 (packLog a.steps + 4))
    (ho : Same (BlB (P.blocks a.claim.point.length)) m.dmem m'.dmem) : SkHeld a d m0 P x m' := by
  refine H.to (fun q hq ↦ ?_) ho
  obtain ⟨ab, hab, j, h1, h2, rfl⟩ := hq
  by_cases h : ab = (1392, 1393)
  · subst h
    obtain rfl : j = 1392 := by simp only at h1 h2; omega
    have e0 := WordAt.byte H.nLog (i := 0) (by decide)
    have e1 := WordAt.byte hn (i := 0) (by decide)
    rw [BitVec.add_zero] at e0 e1
    rw [e0, e1]
  · refine hd _ ⟨ab, ?_, j, h1, h2, rfl⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
    tauto

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {st s0 : MachineState} {M : MachineState → Prop} {B V C : BitVec 64}

/-- **The sizes** (`3666` to `3711`). -/
theorem RoundAt.sizes (hp : NativeRustcX64.Placed code k) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) (packLog a.steps) d) (hs : a.table.2 = 7200 * nRows a ∧ a.pads.2 = 9600)
    (H : RoundAt k rt S a d m0 lines P x sp pf pv B V C st) (cont : ∀ st', SizesAt k rt S a d m0 lines P x sp pf pv B V C st' → Goes k s0 M st') : Goes k s0 M st := by
  obtain ⟨σ, A⟩ := H.at_
  have h5 := N.low
  have hT51 := N.high
  have hk0 : ∀ b ∈ (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length, KeptB (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) b := fun _ h ↦ .inl h
  have sub : ∀ b' ∈ P.blocks a.claim.point.length, b' ∈ (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have sub3 : ∀ b' ∈ roundBl (p3 P B V C), b' ∈ (V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length := fun _ h ↦ by
    simp only [roundBl, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  obtain ⟨-, -, w80⟩ := A.run.wit_words he N
  have hdep : ∀ i < 8, st.data.dmem.get? ((a.call rt S m0).l + BitVec.ofNat 64 (368 + i)) = some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 12) i) := fun i hi ↦ by
    have := WordAt.byte H.early.depth hi
    rw [show lf m0 352 = (a.call rt S m0).l + BitVec.ofNat 64 368 from lf_eq (a.call rt S m0) 352, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    refine this.trans ?_
    rw [NativeRustcX64.Sym.byteOf, Nat.pow_mul]
    rfl
  refine A.walkG hp he A.pc 0 (fx := []) (w := []) (r := [((a.call rt S m0).wit, 88)]) maRun (by decide) ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun b hb ↦ List.mem_singleton.mp hb ▸ A.run.wit_reg he N) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial ⟨(fe (c := a.call rt S m0) H.early.witness).trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨hdep, trivial⟩ trivial fun T hT s1 W1 b1 L1 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E1 : Eff (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) [(0, 16), (656, 664)] st.data.dmem s1.data.dmem := walk_eff he A.run L1 hk0 fun _ h ↦ absurd h List.not_mem_nil
  have A1 : AtL k (a.call rt S m0) lines ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) sp pf pv σ 3685 s1 := ⟨b1, W1.stop⟩
  have rd1 : reg s1.data .rdx = BitVec.ofNat 64 12 := W1.regs (.rdx, .lit 12) (by simp [toMA])
  have hnl : ((fL 1392).eval (sE st.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec)).toNat % 256 = packLog a.steps + 4 := by
    have L := A.run.lst he A.rsp A.df
    have hw : WordAt st.data.dmem (lf m0 1392) 8 (wordOf st.data.dmem (lf m0 1392) 8) := ⟨fun i hi ↦ by
      rw [show lf m0 1392 = (a.call rt S m0).l + BitVec.ofNat 64 1408 from lf_eq (a.call rt S m0) 1392, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (L.frameAt (by omega)).1, rfl⟩
    have h1 := (word_low hw).2.symm.trans H.sk.nLog.2
    rw [fe' (c := a.call rt S m0) hw, BitVec.toNat_ofNat]
    omega
  have r14 : reg s1.data .r14 = BitVec.ofNat 64 (2 ^ (packLog a.steps - 4)) := (W1.regs (.r14, mS) (by simp [toMA])).trans (mS_val hnl h5 hT51)
  have rcx : reg s1.data .rcx = BitVec.ofNat 64 (packLog a.steps + 4) := (W1.regs (.rcx, nLogS) (by simp [toMA])).trans (nLogS_val hnl hT51)
  have w640 : FW m0 s1.data 640 a.witness.written := by
    have := W1.fw (o := 656) (v := .load 1 80 8) (by simp [toMA]) (eval_load (r := 1) (off := 80) (env := sE st.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec) (v := a.witness.written) w80)
    have hlt : a.witness.written < 2 ^ 64 := Nat.lt_of_le_of_lt N.written (Nat.pow_lt_pow_right (by decide) (by show packLog a.steps - 5 < 64; omega))
    rwa [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  refine Goes.cpsR (P := fun s2 ↦ AtL k (a.call rt S m0) lines ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) sp pf pv σ 3686 s2 ∧ (∀ q, s2.data.dmem.get? q = s1.data.dmem.get? q) ∧
      (reg s2.data .rax).setWidth 8 = BitVec.ofNat 8 2 ∧ ∀ r, r ≠ .rax → reg s2.data r = reg s1.data r)
    (fun R cont ↦ A1.divb hp he code_3685 (u := 24) (v := 12) ?_ ?_ (by decide) (by decide) (by decide) fun st' h1 h2 h3 h4 _ ↦ cont st' ⟨h1, h2, h3, h4⟩) ?_
  · rw [show reg s1.data .rax = _ from W1.regs (.rax, .un (.zext .W8) .W32 (.bin .merge .W8 (.load 1 80 8) (.lit 24))) (by simp [toMA])]
    show low .W16 ((UnOp.zext .W8).apply .W32 (BinOp.apply .merge .W8 ((Sym.load 1 80 8).eval _) (BitVec.ofNat 64 24))) = _
    have m := congrArg BitVec.toNat (ProverX64V3Clmul.KeccakGkr.Prove.low8_merge ((Sym.load 1 80 8).eval (sE st.data (a.call rt S m0) [] [] [((a.call rt S m0).wit, 88)] (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 24))
    rw [toNat_low, toNat_low] at m
    apply BitVec.eq_of_toNat_eq
    rw [toNat_low, zext8_toNat]
    exact congrArg (· % 2 ^ Width.W16.bits) m
  · rw [rd1]; decide
  rintro s2 ⟨A2, hm2, hal, hr2⟩ - -
  have E2 : Eff (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) [(0, 16), (656, 664)] st.data.dmem s2.data.dmem := E1.trans fun q _ ↦ hm2 q
  have r13 : reg s2.data .r13 = (a.call rt S m0).scr := (hr2 .r13 (by decide)).trans ((W1.regs (.r13, .reg .r13) (by simp [toMA])).trans H.r13)
  obtain ⟨-, t8, t16, -, t32, t40, -, -⟩ := he.scratchAt
  have k8 := LRun.scr_word he A2.run (o := 8) (by decide) t8
  have k16 := LRun.scr_word he A2.run (o := 16) (by decide) t16
  have k32 := LRun.scr_word he A2.run (o := 32) (by decide) t32
  have k40 := LRun.scr_word he A2.run (o := 40) (by decide) t40
  have sk2 := H.sk.eff E2 (by decide) sub
  refine walkO hp he A2 3711 (fx := []) [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (nw := 0) mbRun (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (fun x hx ↦ by obtain rfl := List.mem_singleton.mp hx; exact ⟨.inr scr_mem, (show 0 < 48 by decide), (show 0 + 48 ≤ 48 by decide)⟩) .nil (fun _ h ↦ absurd h List.not_mem_nil) trivial
    ⟨al_ok (b := (a.call rt S m0).scr + BitVec.ofNat 64 0) (n := 48) rfl (r13.trans (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial fun T hT s3 W3 b3 E3 ↦ ?_
  have hrow : 7200 * 2 ^ (packLog a.steps - 3) < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show packLog a.steps - 3 ≤ 48 by omega)
    omega
  have e14 : (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)).regs .r14 = BitVec.ofNat 64 (2 ^ (packLog a.steps - 4)) := (hr2 .r14 (by decide)).trans r14
  have htab := tabS_val (env := oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)) hal e14 h5 hT51
  have ld : ∀ {o v : Nat}, WordAt s2.data.dmem ((a.call rt S m0).scr + BitVec.ofNat 64 o) 8 v → (Sym.load 1 o 8).eval (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)) = BitVec.ofNat 64 v := fun {o v} h ↦
    eval_load (r := 1) (off := o) (env := oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)) (by rw [Env.base_eq (b := (a.call rt S m0).scr + BitVec.ofNat 64 0) (n := 48) rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h)
  have l16 := ld k16
  have hlen : (a.call rt S m0).tb.2 = 7200 * 2 ^ (packLog a.steps - 3) := hs.1
  rw [hlen] at l16
  have n16 : ((Sym.load 1 16 8).eval (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711))).toNat = 7200 * 2 ^ (packLog a.steps - 3) := by rw [l16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrow]
  have ntab : (tabS.eval (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711))).toNat = 4800 * 2 ^ (packLog a.steps - 3) := by rw [htab, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfit : fitS.eval (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)) = false := by
    rw [fitS, ev_ult, n16, ntab]
    exact decide_eq_false (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  swap
  · have := W3.conds (fitS, true) (by simp [toMBd])
    rw [hfit] at this
    cases this
  have E3 : Eff (a.call rt S m0) ((V, 115200) :: (B, 442368) :: (C, 38400) :: P.blocks a.claim.point.length) ((0, 16) :: toMB.fr) s2.data.dmem s3.data.dmem := E3 _ fun b hb ↦ ⟨hk0 b hb, fun _ h ↦ absurd h List.not_mem_nil⟩
  have A3 := W3.call he A2 (fun q ⟨y, hy, _⟩ ↦ absurd hy List.not_mem_nil) rfl rfl
  have wd : ∀ {o v : Nat} {y : Sym}, (0, o + 16, y) ∈ toMB.words → v < 2 ^ 64 → y.eval (oE s2.data (a.call rt S m0) [] [] [⟨((a.call rt S m0).scr, 48), 0, 48⟩] (k + 3711)) = BitVec.ofNat 64 v → FW m0 s3.data o v := fun h hv e ↦ by
    have := W3.fw h e
    rwa [← lf_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
  have wl : FW m0 s3.data 1392 (packLog a.steps + 4) := wd (y := .reg .rcx) (by simp [toMB]) (by omega) ((hr2 .rcx (by decide)).trans rcx)
  refine cont s3 ⟨⟨_, A3⟩, (W3.regs (.rdi, .ptr 0 49872) (by simp [toMB])).trans (ev_ptr0 (c := a.call rt S m0) 49872), (W3.regs (.rsi, fL 1440) (by simp [toMB])).trans (fe (c := a.call rt S m0) sk2.words3.point),
    (W3.regs (.rdx, fL 1448) (by simp [toMB])).trans (fe' (c := a.call rt S m0) sk2.words3.nRs), (W3.regs (.r14, .reg .r14) (by simp [toMB])).trans e14,
    sk2.toN (E3.fr (by decide)) (by have := word_low wl; rwa [Nat.mod_eq_of_lt (show packLog a.steps + 4 < 256 by omega)] at this) (E3.bls sub), (H.new.eff E2 (by decide) sub3).eff E3 (by decide) sub3,
    ⟨?_, ⟨?_, ?_⟩, ?_, ?_, wl, ?_, ?_⟩, fwSame (E3.fr (R := [(1824, 1832)]) (by decide)) (by decide) (fwSame (E2.fr (R := [(1824, 1832)]) (by decide)) (by decide) H.early.scratch)⟩
  · exact fwSame (E3.fr (R := [(640, 648)]) (by decide)) (by decide) (WordAt.of_agree w640 fun i _ ↦ hm2 _)
  · exact wd (y := .load 1 8 8) (by simp [toMB]) (BitVec.isLt _) (ld k8)
  · exact wd (y := tabS) (by simp [toMB]) (by show 4800 * 2 ^ (packLog a.steps - 3) < _; omega) htab
  · refine wd (y := .bin .sub .W64 (.load 1 16 8) tabS) (by simp [toMB]) (by show 2400 * 2 ^ (packLog a.steps - 3) < _; omega) ((ProverAsm.Whir.X64.FoldRows.sub64 _ _).trans ?_)
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [n16, ntab]; omega), n16, ntab, BitVec.toNat_ofNat]
    show _ = 2400 * 2 ^ (packLog a.steps - 3) % 2 ^ 64
    omega
  · exact wd (y := segS) (by simp [toMB]) (by decide) (segS_val hal)
  · exact wd (y := .load 1 32 8) (by simp [toMB]) (BitVec.isLt _) (ld k32)
  · have h := ld k40
    rw [show (a.call rt S m0).pdb.2 = 9600 from hs.2] at h
    exact wd (y := .load 1 40 8) (by simp [toMB]) (by decide) h

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.RoundAt.sizes
