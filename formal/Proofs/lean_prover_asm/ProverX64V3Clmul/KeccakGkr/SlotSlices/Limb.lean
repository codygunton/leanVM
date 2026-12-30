module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Fold
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Fold
import ProverX64V3Clmul.KeccakGkr.FoldGroup.TrBlock
import ProverAsm.Heavy

/-!
# `slot_slices`' task: the three limbs of the fold

`limb_step`: one pass of the limbs' loop (directive 190), the two halves' column loops and transposes. `fold_limbs`: from the loop's first head
to directive 410, the word buffer is `fold_columns`' (`wb`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1 ProverX64V3Clmul.KeccakGkr.FoldGroup

@[expose] public section

/-- **What the fold reads**: the columns in the frame, and the `BitFold`'s 768 nibble tables of 64 bytes at `nib`. -/
structure FoldIn [Host] (x : Ctx) (bs : List (BitVec 64 × Nat)) (nib : BitVec 64) (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (st : MachineState) : Prop where
  rsp : rspOf st.data = x.B + 8#64
  r15 : reg st.data .r15 = x.B + BitVec.ofNat 64 3312
  fr : WinOk x bs st.data.dmem (x.B, 5384)
  wr : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i)
  win : WinOk x bs st.data.dmem (nib, 49152)
  val : ∀ e < 768, ∀ h < 2, ∀ i < 32, st.data.dmem.get? (nib + BitVec.ofNat 64 (64 * e + 32 * h + i)) = some (nibs e h i)
  off : ∀ i < 49152, ¬ InRange (x.B + BitVec.ofNat 64 160) 1536 (nib + BitVec.ofNat 64 i)
  cols : ColsAt x inp 32 st.data.dmem
  mask : Mask14 st.data

/-- The first `n` bytes of the word buffer. -/
def WordsAt (x : Ctx) (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (n : Nat) (d : DataMem) : Prop :=
  ∀ o < n, d.get? (x.B + BitVec.ofNat 64 (160 + o)) = some (wb nibs (colB inp) 32 o)

/-- The limbs' loop after `kk` limbs, at directive `i`, from `s0`. -/
structure LimbAt [Host] (x : Ctx) (k : Nat) (nib : BitVec 64) (nibs : Nat → Nat → Nat → UInt8) (inp : Nat → UInt8) (s0 : MachineState) (i kk : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  stp : Stp [.rax, .rcx, .rdx, .r13] (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 st
  rax : reg st.data .rax = BitVec.ofNat 64 (512 * kk)
  r13 : reg st.data .r13 = nib + BitVec.ofNat 64 (480 + 512 * kk)
  mask : Mask14 st.data
  words : WordsAt x nibs inp (512 * kk) st.data.dmem

end

sym_walk w190 := run code jt [202] 190 headF
sym_walk w259 := run code jt [309] 259 (trS 152)
sym_walk w366 := run code jt [190, 410] 366 (trS 408)

public section

theorem tr0_ok : wordsOk w259.S0.mem 0 256 trF = true := by heavy_decide
theorem tr1_ok : wordsOk w366.S0.mem 0 256 trF = true := by heavy_decide

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

omit [Host] in
/-- The window's bytes in the frame. -/
theorem fr_in {o n i : Nat} (hB : NoWrap x.B 5384) (ho : o + n ≤ 5384) (hi : i < 5384) :
    InRange (x.B + BitVec.ofNat 64 o) n (x.B + BitVec.ofNat 64 i) ↔ o ≤ i ∧ i < o + n := by
  unfold NoWrap at hB
  by_cases hn : n = 0
  · subst hn
    constructor
    · intro h
      exact absurd h (by unfold InRange; omega)
    · omega
  have : NoWrap (x.B + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  rw [Sym.inRange_iff this, Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
  omega

theorem mask_kept {env : Env} {m m' : MachineData} {S : SState} (hz : env.zmms = m.zmms.get512) (hm : Match env S m') (hS : S.vreg .mm14 = some (atomsL .mm14))
    (h : Mask14 m) : Mask14 m' := fun i hi ↦ by rw [eq_of_vecOk_atoms (hm.vregs .mm14 _ hS), hz]; exact h i hi

theorem acc_zero {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') (hS : ((List.range 8).all fun i ↦ S.vreg (accE i) == some zeroL) = true) :
    AccAt m' fun _ ↦ 0 := fun i hi ↦ by
  rw [eq_zero_of_vecOk_zeroL (hm.vregs _ _ (beq_iff_eq.1 (List.all_eq_true.1 hS i (List.mem_range.2 hi))))]
  simp

theorem tr_wins {d : DataMem} (hB : WinOk x bs d (x.B, 5384)) (hwr : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 256 ≤ 1536) :
    Wins x bs d [(x.B + BitVec.ofNat 64 (160 + o), 256)] [] := by
  refine ⟨fun r hr ↦ ?_, fun i r hi ↦ .inr ?_⟩
  · cases List.mem_singleton.1 hr
    exact hB.sub (by omega) (by decide)
  · obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 hi
    have hi0 : i = 0 := by simpa using hl
    subst hi0
    have e' : (x.B + BitVec.ofNat 64 (160 + o), 256) = r := e
    subst e'
    refine ⟨fun j hj ↦ by rw [add_off]; exact hwr _ (by have : j < 256 := hj; omega), fun j r' hj hr' ↦ ?_⟩
    have := (List.getElem?_eq_some_iff.1 hr').1
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- **One transpose**: from the accumulators `A` to 256 bytes of the word buffer at `160 + o`. -/
theorem tr_win {st st' : MachineState} (hB : WinOk x bs st.data.dmem (x.B, 5384)) (hwr : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 256 ≤ 1536)
    {L : List Reg64} {S : SState} (hK : keepsR S L = true) (hwi : writesWithin S [(0, 0, 256)] = true) (hS : wordsOk S.mem 0 256 trF = true)
    (hm : Match (wenv st.data [(x.B + BitVec.ofNat 64 (160 + o), 256)] []) S st'.data) {A : Nat → BitVec 256} (hacc : AccAt st.data A) :
    Stp L (InRange (x.B + BitVec.ofNat 64 160) 1536) st st' ∧ (∀ i < 256, st'.data.dmem.get? (x.B + BitVec.ofNat 64 (160 + o + i)) = some (trByte A i)) ∧
      ∀ i < 5384, (i < 160 + o ∨ 160 + o + 256 ≤ i) → st'.data.dmem.get? (x.B + BitVec.ofNat 64 i) = st.data.dmem.get? (x.B + BitVec.ofNat 64 i) := by
  have hW : Wins x bs st.data.dmem [(x.B + BitVec.ofNat 64 (160 + o), 256)] [] := tr_wins hB hwr ho
  have hs := hW.stp hm hK (r := 0) rfl hwi
  refine ⟨⟨hs.regs, hs.df, hs.same.mono fun q hq ↦ ?_, hs.kept⟩, fun i hi ↦ ?_, fun i hi hi' ↦ hs.same _ fun hq ↦ ?_⟩
  · have hn := (hW.each _ (List.mem_singleton.2 rfl)).noWrap
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hn).1 hq).1 ((Sym.inRange_iff hn).1 hq).2
    have hu : u < 256 := hu
    rw [add_off, fr_in hB.noWrap (by decide) (by omega)]
    omega
  · have := tr_bytes hm rfl (a := x.B + BitVec.ofNat 64 (160 + o)) rfl hS hacc i hi
    rwa [add_off] at this
  · rw [fr_in hB.noWrap (by omega) hi] at hq
    omega

theorem fold_base (m : MachineData) (a b : BitVec 64) : Match (wenv m [(a, 32), (b, 512)] [0, 1]) (initRo [0, 1] [32, 512]) m :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial

theorem foldS0_match {m : MachineData} {a b : BitVec 64} (h1 : reg m .rsp + reg m .rdx = a + BitVec.ofInt 64 (-3272)) (h2 : reg m .rcx = b + BitVec.ofInt 64 480) :
    Match (wenv m [(a, 32), (b, 512)] [0, 1]) foldS0 m :=
  Match.withAtoms rfl _ (((fold_base m a b).withAlias (x := .bin .add .W64 (.reg .rsp) (.reg .rdx)) (r := 0) (o := -3272) h1).withAlias (x := .reg .rcx) (r := 1) (o := 480) h2)

theorem foldS1_match {m : MachineData} {a b : BitVec 64} (h1 : reg m .rdx = a + BitVec.ofInt 64 0) (h2 : reg m .r13 + reg m .rcx = b + BitVec.ofInt 64 480) :
    Match (wenv m [(a, 32), (b, 512)] [0, 1]) foldS1 m :=
  Match.withAtoms rfl _ (((fold_base m a b).withAlias (x := .reg .rdx) (r := 0) (o := 0) h1).withAlias (x := .bin .add .W64 (.reg .r13) (.reg .rcx)) (r := 1) (o := 480) h2)

theorem tr_base (m : MachineData) (a : BitVec 64) : Match (wenv m [(a, 256)] []) (initRo [] [256]) m :=
  match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial trivial

theorem headF_match (m : MachineData) : Match (wenv m [] []) headF m :=
  Match.withAtoms rfl _ (match_ofMachine_ro (ro := []) (sregions := []) (known := []) trivial trivial trivial trivial trivial)

omit [Host] in
theorem tr_addr (b z y : BitVec 64) : b + 8#64 + z = b + (BitVec.ofNat 64 8 + z + y) + -y := by
  rw [← BitVec.add_assoc b, ← BitVec.add_assoc b, BitVec.add_assoc _ y, BitVec.add_right_neg, BitVec.add_zero]

omit [Host] in
theorem trS_addr (b : BitVec 64) {kk o c : Nat} (hc : 160 + o = 8 + 512 * kk + c) :
    b + 8#64 + BitVec.ofNat 64 (512 * kk) = b + BitVec.ofNat 64 (160 + o) + BitVec.ofInt 64 (-(c : Int)) := by
  have e : BitVec.ofNat 64 (160 + o) = BitVec.ofNat 64 8 + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 c := by
    rw [hc, BitVec.ofNat_add (8 + 512 * kk) c, BitVec.ofNat_add 8 (512 * kk)]
  rw [e, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  exact tr_addr _ _ _

theorem trS_match {m : MachineData} {a b : BitVec 64} {z : BitVec 64} {c : Nat} (hrsp : reg m .rsp = b + 8#64) (hrax : reg m .rax = z)
    (e : b + 8#64 + z = a + BitVec.ofInt 64 (-(c : Int))) : Match (wenv m [(a, 256)] []) (trS c) m := by
  have e' : (Sym.bin .add .W64 (.reg .rsp) (.reg .rax)).eval (wenv m [(a, 256)] []) = (wenv m [(a, 256)] []).base 0 + BitVec.ofInt 64 (-(c : Int)) := by
    show reg m .rsp + reg m .rax = a + _
    rw [hrsp, hrax, e]
  exact Match.withAtoms rfl _ ((tr_base m a).withAlias e')

omit [Host] in
theorem col0_addr (b z : BitVec 64) : b + 8#64 + (0#64 + z) = b + BitVec.ofNat 64 3280 + z + BitVec.ofInt 64 (-3272) := by
  rw [show BitVec.ofInt 64 (-3272) = 8#64 - BitVec.ofNat 64 3280 by decide, BitVec.zero_add]
  generalize BitVec.ofNat 64 3280 = y
  bv_omega

omit [Host] in
theorem nib_addr (n y z : BitVec 64) : n + (BitVec.ofNat 64 480 + y) + z = n + y + z + BitVec.ofInt 64 480 := by
  rw [show BitVec.ofInt 64 480 = BitVec.ofNat 64 480 by decide]
  generalize BitVec.ofNat 64 480 = w
  bv_omega

omit [Host] in
/-- The loops' tests: the counter `c (j + 1)` against its end. -/
theorem cnt_beq {c j : Nat} (hc : 0 < c) (hj : j < 32) (hs : c * 32 < 2 ^ 64) :
    (BitVec.ofNat 64 (c * (j + 1)) == BitVec.ofNat 64 (c * 32)) = decide (j + 1 = 32) := by
  by_cases h : j + 1 = 32
  · rw [h]; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e
    have : c * (j + 1) ≤ c * 32 := Nat.mul_le_mul_left _ (by omega)
    exact h (Nat.eq_of_mul_eq_mul_left hc (ofNat_inj (by omega) hs e))

omit [Host] in
theorem cnt64 {j : Nat} (hj : j < 32) : (BitVec.ofNat 64 (64 * (j + 1)) == BitVec.ofNat 64 2048) = decide (j + 1 = 32) :=
  cnt_beq (c := 64) (by decide) hj (by decide)

omit [Host] in
theorem cnt1536 {j : Nat} (hj : j < 32) : (BitVec.ofNat 64 (1536 * (j + 1)) == BitVec.ofNat 64 49152) = decide (j + 1 = 32) :=
  cnt_beq (c := 1536) (by decide) hj (by decide)

omit [Host] in
/-- The word buffer after limb `kk`: the two halves' stores over the limbs below. -/
theorem words_next {nibs : Nat → Nat → Nat → UInt8} {inp : Nat → UInt8} {kk : Nat} {d2 d3 d4 d5 : DataMem} (hkk : kk < 3)
    (h : WordsAt x nibs inp (512 * kk) d2) (b3 : ∀ i < 256, d3.get? (x.B + BitVec.ofNat 64 (160 + 512 * kk + i)) = some (trByte (accN nibs (colB inp) kk 0 32) i))
    (f3 : ∀ i < 5384, (i < 160 + 512 * kk ∨ 160 + 512 * kk + 256 ≤ i) → d3.get? (x.B + BitVec.ofNat 64 i) = d2.get? (x.B + BitVec.ofNat 64 i))
    (e4 : ∀ q, d4.get? q = d3.get? q)
    (b5 : ∀ i < 256, d5.get? (x.B + BitVec.ofNat 64 (160 + (512 * kk + 256) + i)) = some (trByte (accN nibs (colB inp) kk 1 32) i))
    (f5 : ∀ i < 5384, (i < 160 + (512 * kk + 256) ∨ 160 + (512 * kk + 256) + 256 ≤ i) → d5.get? (x.B + BitVec.ofNat 64 i) = d4.get? (x.B + BitVec.ofNat 64 i)) :
    WordsAt x nibs inp (512 * (kk + 1)) d5 := fun o ho ↦ by
  by_cases h1 : 512 * kk + 256 ≤ o
  · obtain ⟨u, rfl⟩ : ∃ u, o = 512 * kk + 256 + u := ⟨o - (512 * kk + 256), by omega⟩
    have := b5 u (by omega)
    rw [Nat.add_assoc 160] at this
    rw [this, wb_eq kk 1 (by omega) (by decide), show 512 * kk + 256 + u - 512 * kk - 256 * 1 = u by omega]
    rfl
  · rw [f5 (160 + o) (by omega) (by omega), e4]
    by_cases h2 : 512 * kk ≤ o
    · obtain ⟨u, rfl⟩ : ∃ u, o = 512 * kk + u := ⟨o - 512 * kk, by omega⟩
      have := b3 u (by omega)
      rw [Nat.add_assoc 160] at this
      rw [this, wb_eq kk 0 (by omega) (by decide), show 512 * kk + u - 512 * kk - 256 * 0 = u by omega]
      rfl
    · rw [f3 (160 + o) (by omega) (by omega)]
      exact h o (by omega)

theorem limb_step (hp : Placed code k) {nib : BitVec 64} {nibs : Nat → Nat → Nat → UInt8} {inp : Nat → UInt8} {s0 : MachineState} (h0 : FoldIn x bs nib nibs inp s0)
    {kk : Nat} {st : MachineState} (hkk : kk < 3) (h : LimbAt x k nib nibs inp s0 190 kk st) :
    Eventually (x.tr bs) (fun st' ↦ if kk + 1 = 3 then LimbAt x k nib nibs inp s0 410 3 st' else LimbAt x k nib nibs inp s0 190 (kk + 1) st') st := by
  have hBn := h0.fr.noWrap
  have hNn := h0.win.noWrap
  unfold NoWrap at hBn hNn
  simp only at hBn hNn
  -- What the loop keeps of `s0`.
  have rsp : ∀ {L : List Reg64} {Z : BitVec 64 → Prop} {s : MachineState}, Stp L Z s0 s → L.contains .rsp = false → rspOf s.data = x.B + 8#64 :=
    fun hs hL ↦ (hs.regs .rsp hL).trans h0.rsp
  have colsA : ∀ {L : List Reg64} {s : MachineState}, Stp L (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s → ∀ j < 32, ∀ q < 64,
      s.data.dmem.get? (x.B + BitVec.ofNat 64 (3280 + (64 * j + q))) = some (colB inp j q) := fun hs j hj q hq ↦
    (hs.same _ fun h ↦ by rw [fr_in h0.fr.noWrap (by decide) (by omega)] at h; omega).trans (h0.cols j hj q hq)
  have tabA : ∀ {L : List Reg64} {s : MachineState}, Stp L (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s → ∀ j < 32, ∀ t < 16, ∀ p < 32,
      s.data.dmem.get? (nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j) + BitVec.ofNat 64 (32 * t + p)) =
        some (nibs (24 * j + 8 * kk + t / 2) (t % 2) p) := fun hs j hj t ht p hp ↦ by
    rw [add_off, add_off, hs.same _ (h0.off _ (by omega)),
      show 512 * kk + (1536 * j + (32 * t + p)) = 64 * (24 * j + 8 * kk + t / 2) + 32 * (t % 2) + p by omega]
    exact h0.val _ (by omega) _ (by omega) _ hp
  have nwA : ∀ {L : List Reg64} {Z : BitVec 64 → Prop} {s : MachineState}, Stp L Z s0 s → ∀ j < 32,
      WinOk x bs s.data.dmem (nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j), 512) := fun hs j hj ↦ by
    rw [add_off]; exact (h0.win.kept hs.kept).sub (by omega) (by decide)
  -- The head: the accumulators cleared.
  have W0 : Wins x bs st.data.dmem [] [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun i r h ↦ by simp at h⟩
  refine W0.walk hp w190 (ret := 0) h.pc (headF_match _) ⟨trivial, trivial⟩
    ⟨fun s1 ⟨m1, _, p1⟩ ↦ ?_, trivial⟩
  have t1 : Stp [.rax, .rcx, .rdx, .r13] (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s1 :=
    h.stp.trans (W0.stp_nil m1 (L := [.rcx, .rdx]) (by decide +kernel) (by decide +kernel)) (by regs_sub) fun q hq ↦ hq.elim id False.elim
  have same1 : ∀ q, s1.data.dmem.get? q = st.data.dmem.get? q := W0.same_nil m1 (by decide +kernel)
  have mask1 := mask_kept rfl m1 (by decide +kernel) h.mask
  have acc1 := acc_zero m1 (by decide +kernel)
  have rcx1 : reg s1.data .rcx = nib + BitVec.ofNat 64 (480 + 512 * kk) := (m1.regs .rcx (.reg .r13) (by decide +kernel)).trans h.r13
  have rdx1 : reg s1.data .rdx = 0#64 := m1.regs .rdx (.lit 0) (by decide +kernel)
  -- The first half's column loop.
  obtain ⟨S, S', C⟩ := foldCode_of fold0_ok
  refine eventually_trans _ _ _ _ (fold_loop (nibs := nibs) (cols := colB inp) (kk := kk) (h := 0) hp C (cw := x.B + BitVec.ofNat 64 3280)
    (nw := nib + BitVec.ofNat 64 (512 * kk)) (fun j hj ↦ by rw [add_off]; exact (h0.fr.kept t1.kept).sub (by omega) (by decide)) (nwA t1)
    (fun j hj p hp ↦ by rw [add_off, add_off, Nat.mul_zero, Nat.zero_add]; exact colsA t1 j hj p (by omega))
    (tabA t1) (fun j hj s P ↦ ⟨?_, ?_⟩) p1 rcx1 rdx1 mask1 acc1) fun s2 P2 ↦ ?_
  · refine foldS0_match ?_ ?_
    · show reg s.data .rsp + reg s.data .rdx = x.B + BitVec.ofNat 64 3280 + BitVec.ofNat 64 (64 * j) + BitVec.ofInt 64 (-3272)
      rw [show reg s.data .rsp = x.B + 8#64 from (P.stp.regs .rsp rfl).trans (rsp t1 rfl), P.rdx]
      exact col0_addr _ _
    · show reg s.data .rcx = nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j) + BitVec.ofInt 64 480
      rw [P.rcx, BitVec.ofNat_add]
      exact nib_addr _ _ _
  · simp only [cnd0, SBool.eval, CmpOp.apply, low_W64]
    have e : (Sym.bin .add .W64 (.lit 64) (.reg .rdx)).eval (wenv s.data [(x.B + BitVec.ofNat 64 3280 + BitVec.ofNat 64 (64 * j), 32),
        (nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j), 512)] [0, 1]) = BitVec.ofNat 64 (64 * (j + 1)) := by
      show BitVec.ofNat 64 64 + reg s.data .rdx = _
      rw [P.rdx, BitVec.zero_add, cnt_eq (n := 64 * (j + 1)) (by omega)]
    rw [e]
    exact congrArg Bool.not (cnt64 hj)
  have t2 : Stp [.rax, .rcx, .rdx, .r13] (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s2 := t1.trans P2.stp (by regs_sub) fun q hq ↦ hq.elim id False.elim
  have rax2 : reg s2.data .rax = BitVec.ofNat 64 (512 * kk) := (P2.stp.regs .rax rfl).trans ((m1.regs .rax (.reg .rax) (by decide +kernel)).trans h.rax)
  -- The first transpose.
  have hB2 := h0.fr.kept t2.kept
  refine (tr_wins hB2 h0.wr (o := 512 * kk) (by omega)).walk hp w259 (ret := 0) P2.pc (trS_match (c := 152) (rsp t2 rfl) rax2 (trS_addr _ (by omega))) ⟨trivial, trivial⟩
    ⟨fun s3 ⟨m3, _, p3⟩ ↦ ?_, trivial⟩
  obtain ⟨u3, b3, f3⟩ := tr_win hB2 h0.wr (o := 512 * kk) (by omega) (L := [.rcx, .rdx]) (by decide +kernel) (by decide +kernel) tr0_ok m3 P2.accs
  have t3 : Stp [.rax, .rcx, .rdx, .r13] (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s3 := t2.trans u3 (by regs_sub) fun q hq ↦ hq.elim id id
  have mask3 := mask_kept rfl m3 (by decide +kernel) P2.mask
  have acc3 := acc_zero m3 (by decide +kernel)
  have rcx3 : reg s3.data .rcx = 0#64 := m3.regs .rcx (.lit 0) (by decide +kernel)
  have rdx3 : reg s3.data .rdx = x.B + BitVec.ofNat 64 3312 := (m3.regs .rdx (.reg .r15) (by decide +kernel)).trans ((t2.regs .r15 rfl).trans h0.r15)
  have r133 : reg s3.data .r13 = nib + BitVec.ofNat 64 (480 + 512 * kk) :=
    (u3.regs .r13 rfl).trans ((P2.stp.regs .r13 rfl).trans ((m1.regs .r13 (.reg .r13) (by decide +kernel)).trans h.r13))
  -- The second half's column loop.
  obtain ⟨S, S', C⟩ := foldCode_of fold1_ok
  refine eventually_trans _ _ _ _ (fold_loop (nibs := nibs) (cols := colB inp) (kk := kk) (h := 1) hp C (cw := x.B + BitVec.ofNat 64 3312)
    (nw := nib + BitVec.ofNat 64 (512 * kk)) (fun j hj ↦ by rw [add_off]; exact (h0.fr.kept t3.kept).sub (by omega) (by decide)) (nwA t3)
    (fun j hj p hp ↦ by rw [add_off, add_off, show 3312 + (64 * j + p) = 3280 + (64 * j + (32 * 1 + p)) by omega]; exact colsA t3 j hj _ (by omega))
    (tabA t3) (fun j hj s P ↦ ⟨?_, ?_⟩) p3 rcx3 rdx3 mask3 acc3) fun s4 P4 ↦ ?_
  · refine foldS1_match ?_ ?_
    · show reg s.data .rdx = x.B + BitVec.ofNat 64 3312 + BitVec.ofNat 64 (64 * j) + BitVec.ofInt 64 0
      rw [P.rdx, ptr0]
    · show reg s.data .r13 + reg s.data .rcx = nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j) + BitVec.ofInt 64 480
      rw [P.rcx, (P.stp.regs .r13 rfl).trans r133, BitVec.ofNat_add]
      rw [BitVec.zero_add]
      exact nib_addr _ _ _
  · simp only [cnd1, SBool.eval, CmpOp.apply, low_W64]
    have e : (Sym.bin .add .W64 (.lit 1536) (.reg .rcx)).eval (wenv s.data [(x.B + BitVec.ofNat 64 3312 + BitVec.ofNat 64 (64 * j), 32),
        (nib + BitVec.ofNat 64 (512 * kk) + BitVec.ofNat 64 (1536 * j), 512)] [0, 1]) = BitVec.ofNat 64 (1536 * (j + 1)) := by
      show BitVec.ofNat 64 1536 + reg s.data .rcx = _
      rw [P.rcx, BitVec.zero_add, cnt_eq (n := 1536 * (j + 1)) (by omega)]
    rw [e]
    exact congrArg Bool.not (cnt1536 hj)
  have t4 : Stp [.rax, .rcx, .rdx, .r13] (InRange (x.B + BitVec.ofNat 64 160) 1536) s0 s4 := t3.trans P4.stp (by regs_sub) fun q hq ↦ hq.elim id False.elim
  have rax4 : reg s4.data .rax = BitVec.ofNat 64 (512 * kk) := (P4.stp.regs .rax rfl).trans ((u3.regs .rax rfl).trans rax2)
  have r134 := (P4.stp.regs .r13 rfl).trans r133
  -- The second transpose, and the next limb.
  have hB4 := h0.fr.kept t4.kept
  have fin : ∀ s5 i, Match (wenv s4.data [(x.B + BitVec.ofNat 64 (160 + (512 * kk + 256)), 256)] []) w366.S0 s5.data → s5.pc = Host.addrOf (k + i) →
      LimbAt x k nib nibs inp s0 i (kk + 1) s5 := fun s5 i m5 p5 ↦ by
    obtain ⟨u5, b5, f5⟩ := tr_win hB4 h0.wr (o := 512 * kk + 256) (by omega) (L := [.rax, .r13]) (by decide +kernel) (by decide +kernel) tr1_ok m5 P4.accs
    refine ⟨p5, t4.trans u5 (by regs_sub) fun q hq ↦ hq.elim id id, ?_, ?_, mask_kept rfl m5 (by decide +kernel) P4.mask,
      words_next hkk (d2 := s2.data.dmem) (fun o ho ↦ by rw [P2.stp.same _ id, same1]; exact h.words o ho) b3 f3 (fun q ↦ P4.stp.same q id) b5 f5⟩
    · refine (m5.regs .rax (.bin .add .W64 (.lit 512) (.reg .rax)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 512 + reg s4.data .rax = _
      rw [rax4, cnt_eq (n := 512 * (kk + 1)) (by omega)]
    · refine (m5.regs .r13 (.bin .add .W64 (.lit 512) (.reg .r13)) (by decide +kernel)).trans ?_
      show BitVec.ofNat 64 512 + reg s4.data .r13 = _
      rw [r134, BitVec.add_comm, BitVec.add_assoc, cnt_eq (n := 480 + 512 * (kk + 1)) (by omega)]
  have cnd : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 512) (.reg .rax)) (.lit 1536))).eval
      (wenv s4.data [(x.B + BitVec.ofNat 64 (160 + (512 * kk + 256)), 256)] []) = b → (b = false ↔ kk + 1 = 3) := fun b hb ↦ by
    have e : (Sym.bin .add .W64 (.lit 512) (.reg .rax)).eval (wenv s4.data [(x.B + BitVec.ofNat 64 (160 + (512 * kk + 256)), 256)] []) =
        BitVec.ofNat 64 (512 * (kk + 1)) := by
      show BitVec.ofNat 64 512 + reg s4.data .rax = _
      rw [rax4, cnt_eq (n := 512 * (kk + 1)) (by omega)]
    rw [← hb]
    simp only [SBool.eval, CmpOp.apply, e, low_W64, Bool.not_eq_false', beq_iff_eq]
    exact ⟨fun h ↦ by have := ofNat_inj (by omega) (by decide) h; omega, fun h ↦ by rw [h]; rfl⟩
  refine (tr_wins hB4 h0.wr (o := 512 * kk + 256) (by omega)).walk hp w366 (ret := 0) P4.pc (trS_match (c := 408) (rsp t4 rfl) rax4 (trS_addr _ (by omega))) ⟨trivial, trivial, trivial⟩
    ⟨fun s5 ⟨m5, c5, p5⟩ ↦ .done _ ?_, fun s5 ⟨m5, c5, p5⟩ ↦ .done _ ?_, trivial⟩
  · have : ¬ kk + 1 = 3 := fun e ↦ absurd ((cnd _ c5.1).2 e) (by decide)
    rw [ite_eq_right this]
    exact fin s5 _ m5 p5
  · have e := (cnd _ c5.1).1 rfl
    rw [ite_eq_left e]
    exact e ▸ fin s5 _ m5 p5

/-- **The fold of the columns**, from the limbs' loop's first head. -/
theorem fold_limbs (hp : Placed code k) {nib : BitVec 64} {nibs : Nat → Nat → Nat → UInt8} {inp : Nat → UInt8} {s0 : MachineState} (h0 : FoldIn x bs nib nibs inp s0)
    (hpc : s0.pc = Host.addrOf (k + 190)) (hrax : reg s0.data .rax = 0) (hr13 : reg s0.data .r13 = nib + BitVec.ofNat 64 480) :
    Eventually (x.tr bs) (LimbAt x k nib nibs inp s0 410 3) s0 :=
  iter (N := 3) (fun _ _ hj h ↦ limb_step hp h0 hj h) 2 0 s0 rfl ⟨hpc, .refl _, hrax, hr13, h0.mask, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
