module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public import ProverAsm.Runtime.Word
public import ProverAsm.Model.KeccakGkr.Open.Model
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
import ProverAsm.Model.KeccakGkr.Open.SlotSlices
import ProverAsm.Heavy

/-!
# `slot_slices`' task: the columns

The first loop of a task: 32 passes, each the bit transpose of 8 words of the committed block into 64 bytes of the frame
(`bit_transpose_64bytes`). `cols_loop`: byte `q` of column `g` is the model's (`colB`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- **Column `g` at byte `q`**: `bit_transpose_64bytes` of the 64 bytes at `64 g` of the input. -/
def colB (inp : Nat → UInt8) (g q : Nat) : UInt8 :=
  (ProverAsm.Model.KeccakGkr.bitTranspose64Bytes (Array.ofFn (n := 64) fun i ↦ inp (64 * g + i.val))).getD q 0

/-- The masks that the loop keeps in vector registers. -/
def colMasks : List (RegMm × List Nat) :=
  [(.mm7, [9259409632122667136, 9259410735929262208, 1878705283966992512, 1951044352981631104]),
    (.mm8, [576602041703497856, 648941110718136448, 9259429500641378432, 9259430604447973504]),
    (.mm9, [9259542123273783296, 9259542123273783553, 9259542121555329152, 9259542121572171904]),
    (.mm10, [9259542121252159616, 9259542121269002368, 9259542123273787922, 9259542123273788179]),
    (.mm11, [9259414047349047424, 9259415151155642496, 2168061560025546880, 2240400629040185472]),
    (.mm12, [865958317762052224, 938297386776690816, 9259433915867758720, 9259435019674353792]),
    (.mm13, [9259542123273784324, 9259542123273784581, 9259542121622700160, 9259542121639542912]),
    (.mm14, List.replicate 4 47851476196393130), (.mm15, List.replicate 4 225176545447116)]

/-- The words of `.LCPI256_7`. -/
def mask7 : List Nat := [9259542121319530624, 9259542121336373376, 9259542123273788950, 9259542123273789207]

def withLits (S : SState) : List (RegMm × List Nat) → SState
  | [] => S
  | p :: l => withLits (S.setVReg p.1 (p.2.map .lit)) l

/-- The start of a pass: the input's 64 bytes, the output's, the frame's third mask, `.LCPI256_7`. -/
def colS : SState :=
  let S := (((initRo [0, 2, 3] [64, 64, 32, 32] [] [(".LCPI256_7", 3)]).withAlias (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rdx) (.lit 6))) 0 0).withAlias
    (.bin .add .W64 (.reg .rsp) (.reg .rax)) 1 (-3272)).withAlias (.reg .rsp) 2 (-112)
  withLits { S with known := (List.range 4).map (fun j ↦ ⟨2, 8 * j, 8, .lit 4042322160⟩) ++ (List.range 4).map fun j ↦ ⟨3, 8 * j, 8, .lit (mask7.getD j 0)⟩ } colMasks

/-- The bits that a pass stores: bit `b` of word `q` is bit `8 q + b / 8` of the input's word `b % 8`. -/
def colF (q b : Nat) : Bit := (.load 0 (8 * (b % 8)) 8, 8 * q + b / 8)

end

sym_walk w105 := run code jt [105, 169] 105 colS

public section

theorem colB_bit (inp : Nat → UInt8) (g : Nat) {q b : Nat} (hq : q < 64) (hb : b < 8) :
    (colB inp g q).toNat.testBit b = (inp (64 * g + (8 * b + q / 8))).toNat.testBit (q % 8) := by
  unfold colB
  rw [ProverAsm.Model.KeccakGkr.bitTranspose64Bytes, ProverAsm.Model.KeccakGkr.getD_ofFn_lt _ hq]
  simp only
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (ProverAsm.Model.KeccakGkr.packBits_lt _ 8), ProverAsm.Model.KeccakGkr.testBit_packBits]
  simp only [hb, decide_true, Bool.true_and]
  rw [ProverAsm.Model.KeccakGkr.getD_ofFn_lt _ (by omega)]

theorem shl6 (j : Nat) : BitVec.ofNat 64 j <<< 6 = BitVec.ofNat 64 (64 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem mask7_lt : ∀ j < 4, mask7.getD j 0 < 2 ^ 64 := by decide

theorem colF_ok : wordsOk w105.S0.mem 1 64 colF = true := by heavy_decide

section
variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- **What the loop reads**: the input, `2048` bytes at R13; the masks; the output's bytes in the frame are the claim's. -/
structure ColIn (x : Ctx) (bs : List (BitVec 64 × Nat)) (ip : BitVec 64) (inp : Nat → UInt8) (st : MachineState) : Prop where
  rsp : rspOf st.data = x.B + 8#64
  r13 : reg st.data .r13 = ip
  win : WinOk x bs st.data.dmem (ip, 2048)
  val : ∀ i < 2048, st.data.dmem.get? (ip + BitVec.ofNat 64 i) = some (inp i)
  off : ∀ i < 2048, ¬ InRange (x.B + BitVec.ofNat 64 3280) 2048 (ip + BitVec.ofNat 64 i)
  mask : ∀ j < 4, WordAt st.data.dmem (x.B + BitVec.ofNat 64 (120 + 8 * j)) 8 4042322160
  win7 : WinOk x bs st.data.dmem (addrOf ".LCPI256_7", 32)
  val7 : ∀ j < 4, WordAt st.data.dmem (addrOf ".LCPI256_7" + BitVec.ofNat 64 (8 * j)) 8 (mask7.getD j 0)
  off7 : ∀ i < 32, ¬ InRange (x.B + BitVec.ofNat 64 3280) 2048 (addrOf ".LCPI256_7" + BitVec.ofNat 64 i)
  fr : WinOk x bs st.data.dmem (x.B, 5384)
  wr : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i)
  lits : ∀ p ∈ colMasks, VLit st.data p.1 p.2

/-- The columns below `n`, in the frame. -/
@[expose] def ColsAt (x : Ctx) (inp : Nat → UInt8) (n : Nat) (d : DataMem) : Prop :=
  ∀ g < n, ∀ q < 64, d.get? (x.B + BitVec.ofNat 64 (3280 + (64 * g + q))) = some (colB inp g q)

/-- The loop's head after `j` passes, from `s0`. -/
structure ColAt (x : Ctx) (k : Nat) (inp : Nat → UInt8) (s0 : MachineState) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 105)
  stp : Stp [.rax, .rcx, .rdx] (InRange (x.B + BitVec.ofNat 64 3280) 2048) s0 st
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  rax : reg st.data .rax = BitVec.ofNat 64 (64 * j)
  lits : ∀ p ∈ colMasks, VLit st.data p.1 p.2
  done : ColsAt x inp j st.data.dmem

theorem withLits_match {env : Env} {m : MachineData} : ∀ (l : List (RegMm × List Nat)) {S : SState}, Match env S m → (∀ p ∈ l, VLit m p.1 p.2) → Match env (withLits S l) m
  | [], _, h, _ => h
  | p :: l, _, h, hl => withLits_match l (h.withVReg p.1 (hl p List.mem_cons_self).vecOk) fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)

theorem cols_step (hp : Placed code k) {ip : BitVec 64} {inp : Nat → UInt8} {s0 : MachineState} (h0 : ColIn x bs ip inp s0) {j : Nat} {st : MachineState}
    (hj : j < 32) (h : ColAt x k inp s0 j st) :
    Eventually (x.tr bs) (fun st' ↦ if j + 1 = 32 then st'.pc = Host.addrOf (k + 169) ∧
      Stp [.rax, .rcx, .rdx] (InRange (x.B + BitVec.ofNat 64 3280) 2048) s0 st' ∧ ColsAt x inp 32 st'.data.dmem else ColAt x k inp s0 (j + 1) st') st := by
  have hBn := h0.fr.noWrap
  unfold NoWrap at hBn
  simp only at hBn
  have hOn : NoWrap (x.B + BitVec.ofNat 64 3280) 2048 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have out : ∀ i < 64, InRange (x.B + BitVec.ofNat 64 3280) 2048 (x.B + BitVec.ofNat 64 (3280 + 64 * j) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [add_off, show 3280 + 64 * j + i = 3280 + (64 * j + i) by omega, ← add_off]; exact inRange_ofNat (by omega) (by decide)
  have ne : ∀ {a n : Nat} {b : BitVec 64}, 0 < n → NoWrap b n → (∀ i < n, ¬ InRange (x.B + BitVec.ofNat 64 3280) 2048 (b + BitVec.ofNat 64 i)) →
      Apart (x.B + BitVec.ofNat 64 (3280 + 64 * j)) 64 b n := fun {_ n b} hn hb ho ↦ apart_of_off (by decide) hn (fun i hi hq ↦ by
        obtain ⟨u, hu, e⟩ := addr_of_range ((Sym.inRange_iff hb).1 hq).1 ((Sym.inRange_iff hb).1 hq).2
        exact ho u hu (by rw [← e]; exact out i hi)) hb
  let rs : List (BitVec 64 × Nat) := [(ip + BitVec.ofNat 64 (64 * j), 64), (x.B + BitVec.ofNat 64 (3280 + 64 * j), 64), (x.B + BitVec.ofNat 64 120, 32), (addrOf ".LCPI256_7", 32)]
  have hW : Wins x bs st.data.dmem rs [0, 2, 3] := by
    refine ⟨?_, fun i r hi ↦ ?_⟩
    · intro r hr
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (h0.win.kept h.stp.kept).sub (by omega) (by decide)
      · exact (h0.fr.kept h.stp.kept).sub (by omega) (by decide)
      · exact (h0.fr.kept h.stp.kept).sub (by omega) (by decide)
      · exact h0.win7.kept h.stp.kept
    · match i, hi with
      | 0, _ => exact .inl (by decide)
      | 2, _ => exact .inl (by decide)
      | 3, _ => exact .inl (by decide)
      | 1, hi =>
        cases Option.some.inj hi
        refine .inr ⟨fun i hi ↦ by rw [add_off]; exact h0.wr _ (by have : i < 64 := hi; omega), fun u r' hu hr' ↦ ?_⟩
        match u, hr' with
        | 0, hr' =>
          cases Option.some.inj hr'
          exact ne (a := 0) (Nat.succ_pos _) (h0.win.sub (o := 64 * j) (l := 64) (by omega) (by decide)).noWrap fun i hi ↦ by rw [add_off]; exact h0.off _ (by omega)
        | 2, hr' =>
          cases Option.some.inj hr'
          refine ne (a := 0) (Nat.succ_pos _) (h0.fr.sub (o := 120) (l := 32) (by omega) (by decide)).noWrap fun i hi hq ↦ ?_
          have := (Sym.inRange_iff hOn).1 hq
          rw [add_off, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
          omega
        | 3, hr' =>
          cases Option.some.inj hr'
          exact ne (a := 0) (Nat.succ_pos _) h0.win7.noWrap h0.off7
  have hrsp : reg st.data .rsp = x.B + 8#64 := (h.stp.regs .rsp (by decide)).trans h0.rsp
  have hr13 : reg st.data .r13 = ip := (h.stp.regs .r13 (by decide)).trans h0.r13
  have keep : ∀ {b : BitVec 64} {n v o : Nat}, o + 8 ≤ n → (∀ i < n, ¬ InRange (x.B + BitVec.ofNat 64 3280) 2048 (b + BitVec.ofNat 64 i)) →
      WordAt s0.data.dmem (b + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v := fun ho hq hw ↦
    hw.of_agree fun i hi ↦ by rw [add_off]; exact h.stp.same _ (hq _ (by omega))
  have w4 : ∀ j < 4, WordAt st.data.dmem (x.B + BitVec.ofNat 64 120 + BitVec.ofNat 64 (8 * j)) 8 4042322160 := fun j hj ↦ by
    rw [add_off]
    refine keep (n := 152) (by omega) (fun i hi hq ↦ ?_) (h0.mask j hj)
    have := (Sym.inRange_iff hOn).1 hq
    rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
    omega
  have w7 : ∀ j < 4, WordAt st.data.dmem (addrOf ".LCPI256_7" + BitVec.ofNat 64 (8 * j)) 8 (mask7.getD j 0) := fun j hj ↦
    keep (n := 32) (by omega) h0.off7 (h0.val7 j hj)
  have kn : ∀ {b : BitVec 64} {o v : Nat}, v < 2 ^ 64 → WordAt st.data.dmem (b + BitVec.ofNat 64 o) 8 v → ∀ i < 8,
      st.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := fun hv hw i hi ↦ by
    have := Sym.get?_of_word hw.1 hi
    rwa [add_off, ProverAsm.Runtime.word_of_wordAt hw] at this
  have hm : Match (wenv st.data rs [0, 2, 3]) colS st.data := by
    refine withLits_match _ ?_ h.lits
    have m0 : Match (wenv st.data rs [0, 2, 3]) (initRo [0, 2, 3] [64, 64, 32, 32] [] [(".LCPI256_7", 3)]) st.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
    have m1 := ((m0.withAlias (x := .bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rdx) (.lit 6))) (r := 0) (o := 0) ?_).withAlias
      (x := .bin .add .W64 (.reg .rsp) (.reg .rax)) (r := 1) (o := -3272) ?_).withAlias (x := .reg .rsp) (r := 2) (o := -112) ?_
    · refine { m1 with known := fun w hw i hi ↦ ?_ }
      simp only [List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact kn (by decide) (w4 j hj) i hi
      · exact kn (mask7_lt j hj) (w7 j hj) i hi
    · show reg st.data .r13 + (BinOp.apply .shl .W64 (reg st.data .rdx) (BitVec.ofNat 64 6)) = ip + BitVec.ofNat 64 (64 * j) + BitVec.ofInt 64 0
      rw [hr13, h.rdx, ptr0]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [shiftCount_lit .W64 6 (by decide)]
      congr 1
      exact shl6 j
    · show reg st.data .rsp + reg st.data .rax = x.B + BitVec.ofNat 64 (3280 + 64 * j) + BitVec.ofInt 64 (-3272)
      rw [hrsp, h.rax, BitVec.ofNat_add]
      have : BitVec.ofNat 64 3280 = 8#64 + BitVec.ofNat 64 3272 := by decide
      rw [this, show BitVec.ofInt 64 (-3272) = -BitVec.ofNat 64 3272 by decide]
      generalize BitVec.ofNat 64 (64 * j) = z
      generalize BitVec.ofNat 64 3272 = y
      bv_omega
    · show reg st.data .rsp = x.B + BitVec.ofNat 64 120 + BitVec.ofInt 64 (-112)
      rw [hrsp, BitVec.add_assoc]; congr 1
  have post : ∀ st', Match (wenv st.data rs [0, 2, 3]) w105.S0 st'.data → Stp [.rax, .rcx, .rdx] (InRange (x.B + BitVec.ofNat 64 3280) 2048) s0 st' ∧
      reg st'.data .rdx = BitVec.ofNat 64 (j + 1) ∧ reg st'.data .rax = BitVec.ofNat 64 (64 * (j + 1)) ∧ (∀ p ∈ colMasks, VLit st'.data p.1 p.2) ∧
      ColsAt x inp (j + 1) st'.data.dmem := fun st' h1 ↦ by
    have hs := hW.stp h1 (L := [.rax, .rcx, .rdx]) (by decide +kernel) (r := 1) rfl (by decide +kernel)
    have hsub : ∀ q, InRange (x.B + BitVec.ofNat 64 (3280 + 64 * j)) 64 q → InRange (x.B + BitVec.ofNat 64 3280) 2048 q := fun q hq ↦ by
      have hn := (hW.each _ (by simp [rs] : (x.B + BitVec.ofNat 64 (3280 + 64 * j), 64) ∈ rs)).noWrap
      obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hn).1 hq).1 ((Sym.inRange_iff hn).1 hq).2
      exact out u hu
    refine ⟨h.stp.trans hs (by regs_sub) fun q hq ↦ hq.elim id (hsub q), ?_, ?_, fun p hp ↦ .of h1 ?_, fun g hg q hq ↦ ?_⟩
    · refine (h1.regs .rdx (.bin .add .W64 (.reg .rdx) (.lit 1)) (by decide +kernel)).trans ?_
      show reg st.data .rdx + BitVec.ofNat 64 1 = _
      rw [h.rdx, cnt_eq rfl]
    · refine (h1.regs .rax (.bin .add .W64 (.lit 64) (.reg .rax)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 64 + reg st.data .rax = _
      rw [h.rax, cnt_eq (n := 64 * (j + 1)) (by omega)]
    · revert p; decide +kernel
    · by_cases hgj : g = j
      · subst hgj
        obtain ⟨y, hy, hb⟩ := written_bits h1 (r := 1) (a := x.B + BitVec.ofNat 64 (3280 + 64 * g)) (n := 64) rfl (by decide) colF_ok hq
        rw [add_off, show 3280 + 64 * g + q = 3280 + (64 * g + q) by omega] at hy
        rw [hy]
        refine congrArg some (u8_ext fun b hb' ↦ ?_)
        rw [hb b hb', colB_bit _ _ hq hb', colF, show (8 * (q % 8) + b) % 8 = b by omega, show 8 * (q / 8) + (8 * (q % 8) + b) / 8 = q by omega,
          load_bit (a := ip + BitVec.ofNat 64 (64 * g)) rfl (f := fun u ↦ inp (64 * g + (8 * b + u))) (fun u hu ↦ ?_) (by omega)]
        show st.data.dmem.get? _ = _
        rw [add_off, h.stp.same _ (h0.off _ (by omega))]
        exact h0.val _ (by omega)
      · rw [hs.same _ fun hq' ↦ ?_]
        · exact h.done g (by omega) q hq
        · have hn := (hW.each _ (by simp [rs] : (x.B + BitVec.ofNat 64 (3280 + 64 * j), 64) ∈ rs)).noWrap
          have := (Sym.inRange_iff hn).1 hq'
          rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
          omega
  have cnd : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.reg .rax)) (.lit 2048))).eval (wenv st.data rs [0, 2, 3]) = b → (b = false ↔ j + 1 = 32) := fun b hb ↦ by
    have e : (Sym.bin .add .W64 (.lit 64) (.reg .rax)).eval (wenv st.data rs [0, 2, 3]) = BitVec.ofNat 64 (64 * (j + 1)) := by
      show BitVec.ofNat 64 64 + reg st.data .rax = _
      rw [h.rax, cnt_eq (n := 64 * (j + 1)) (by omega)]
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, e, low_W64, Bool.not_eq_false', beq_iff_eq]
    exact ⟨fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega, fun h ↦ by rw [show 64 * (j + 1) = 2048 by omega]; rfl⟩
  refine hW.walk hp w105 h.pc hm ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨h1, c, h3⟩ ↦ .done _ ?_, fun st' ⟨h1, c, h3⟩ ↦ .done _ ?_, trivial⟩
  · have : ¬ j + 1 = 32 := fun e ↦ absurd ((cnd _ c.1).2 e) (by decide)
    rw [ite_eq_right this]
    obtain ⟨a1, a2, a3, a4, a5⟩ := post st' h1
    exact ⟨h3, a1, a2, a3, a4, a5⟩
  · have e := (cnd _ c.1).1 rfl
    rw [ite_eq_left e]
    obtain ⟨a1, -, -, -, a5⟩ := post st' h1
    exact ⟨h3, a1, e ▸ a5⟩

/-- **The columns**, from the loop's first head. -/
theorem cols_loop (hp : Placed code k) {ip : BitVec 64} {inp : Nat → UInt8} {s0 : MachineState} (h0 : ColIn x bs ip inp s0) (hpc : s0.pc = Host.addrOf (k + 105))
    (hrdx : reg s0.data .rdx = 0) (hrax : reg s0.data .rax = 0) :
    Eventually (x.tr bs) (fun st' ↦ st'.pc = Host.addrOf (k + 169) ∧ Stp [.rax, .rcx, .rdx] (InRange (x.B + BitVec.ofNat 64 3280) 2048) s0 st' ∧
      ColsAt x inp 32 st'.data.dmem) s0 :=
  iter (N := 32) (fun _ _ hj h ↦ cols_step hp h0 hj h) 31 0 s0 rfl ⟨hpc, .refl _, hrdx, hrax, h0.lits, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
