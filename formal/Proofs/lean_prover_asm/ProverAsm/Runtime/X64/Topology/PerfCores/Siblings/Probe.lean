module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.State
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.PerfCores.Siblings.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The insert into the set: the probe

`probe_run`: from directive `2465`, the hash in R15 and a table with room, the probe ends at `2538`, a string of the
table is the key, or at `2546` with a bucket for it. The probe visits the groups `probeAt x 0, probeAt x 1, …`; group
`N` has an `EMPTY` byte (`Pr0`), so it ends there at the latest. In a group each byte that is the key's is looked at:
`Cd` is the state there, the bits left in RBX, and `Nx` the state before a group.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.Siblings

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem tabBlk oldAt ctrl_eq add_sub_ofNat Specials GrpAt al0 and_eval
  and_ofNat ofNat_self word_lt)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-! ## The words of the frame -/

/-- **What the loop over the CPUs does not change**: the status' text `(sp, sc)`, the count `cnt` and the list of `n`
CPUs, `cap` words at `q`. -/
structure Pm where
  sp : BitVec 64
  sc : BitVec 64
  cnt : BitVec 64
  cap : BitVec 64
  q : BitVec 64
  n : Nat

/-- **One CPU's**: its number `i` in the list, the file's string, `c` bytes at `p`, and the key, `l` bytes at `ks`. -/
structure Ky where
  i : Nat
  c : BitVec 64
  p : BitVec 64
  ks : BitVec 64
  l : BitVec 64

/-- The blocks of the list and the status. -/
abbrev Pm.L (P : Pm) : List Blk := wordsBlk P.q P.cap.toNat ++ bufBlk P.sp P.sc.toNat

/-- The frame's words in the loop. -/
abbrev Pm.ex (P : Pm) : List (Nat × BitVec 64) :=
  [(152, P.q), (200, P.cap), (56, P.sp), (64, P.cnt), (104, P.sc)]

/-- The list's end. -/
abbrev Pm.fin (P : Pm) : BitVec 64 := P.q + BitVec.ofNat 64 (8 * P.n)

/-- The blocks with the file's string. -/
abbrev Ky.Lf (K : Ky) (P : Pm) : List Blk := bufBlk K.p K.c.toNat ++ P.L

/-- The blocks with the key. -/
abbrev Ky.L (K : Ky) (P : Pm) : List Blk := bufBlk K.ks K.l.toNat ++ K.Lf P

/-- The words with the file's string. -/
abbrev rex (P : Pm) (K : Ky) : List (Nat × BitVec 64) := (744, P.fin) :: (16, K.c) :: (248, K.p) :: P.ex

/-- The words with the key. -/
abbrev px (P : Pm) (K : Ky) : List (Nat × BitVec 64) := (48, K.ks) :: rex P K

/-- The words with the key's byte, 16 times. -/
abbrev tx (P : Pm) (K : Ky) (g g' : BitVec 64) : List (Nat × BitVec 64) := (728, g) :: (736, g') :: px P K

/-- The words at a group: the slot and the stride. -/
abbrev nx (P : Pm) (K : Ky) (g g' s e : BitVec 64) : List (Nat × BitVec 64) := (192, s) :: (240, e) :: tx P K g g'

/-- The words in a group: the slot, the stride, whether there is a slot, the mask, the group. -/
abbrev cx (P : Pm) (K : Ky) (g g' s e f mk gx gy : BitVec 64) : List (Nat × BitVec 64) :=
  (192, s) :: (240, e) :: (304, f) :: (312, mk) :: (712, gx) :: (720, gy) :: tx P K g g'

/-- The offsets of `px`. -/
abbrev osP : List Nat := [48, 744, 16, 248, 152, 200, 56, 64, 104]

/-! ## The states -/

/-- The key's byte, a full one, in each of the 16. -/
def TagOk (g g' : BitVec 64) : Prop := ∃ y : UInt8, y.toNat < 0x80 ∧ Grp g g' fun _ ↦ y

/-- **The table of a probe from `x`**: it has room, and the group `N` has an `EMPTY` byte. -/
structure Pr0 (t : SetTab) (x N : Nat) : Prop where
  big : t.mask ≠ 0
  hN : 16 * N ≤ t.mask
  hE : ∃ j < 16, t.ctrl (t.probeAt x N + j) = ctrlEmpty

/-- The registers that the probe does not change. -/
structure Kr (ctrl : BitVec 64) (P : Pm) (K : Ky) (m : MachineData) : Prop where
  rbp : reg m .rbp = K.l
  r12 : reg m .r12 = ctrl
  r13 : (reg m .r13).toNat < 0x80
  r14 : reg m .r14 = P.q + BitVec.ofNat 64 (8 * K.i)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
  (P : Pm) (K : Ky) (ctrl : BitVec 64) (t : SetTab)

/-- **Before the group `n`**, at `2535`: RCX is `1` if there is a slot. -/
structure Nx (x n : Nat) (m : MachineData) : Prop where
  hs : ∃ σ s g g', Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (nx P K g g' s (BitVec.ofNat 64 (16 * n))) m ∧ TagOk g g' ∧
    (reg m .rcx = 1#64 → SlotOk t s.toNat)
  kr : Kr ctrl P K m
  rdx : reg m .rdx = BitVec.ofNat 64 t.mask
  r15 : reg m .r15 &&& BitVec.ofNat 64 t.mask = BitVec.ofNat 64 (t.probeAt x n)

/-- **In the group `n`**, at `2486` or `2501`: the bits of RBX are the bytes left that are the key's. -/
structure Cd (x n v : Nat) (m : MachineData) : Prop where
  hs : ∃ σ s g g' f gx gy, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P)
    (cx P K g g' s (BitVec.ofNat 64 (16 * n)) f (BitVec.ofNat 64 t.mask) gx gy) m ∧ TagOk g g' ∧
    Grp gx gy (fun j ↦ t.ctrl (t.probeAt x n + j)) ∧ (f = 1#64 → SlotOk t s.toNat)
  kr : Kr ctrl P K m
  r15 : reg m .r15 = BitVec.ofNat 64 (t.probeAt x n)
  cand : Cand (fun j ↦ (t.ctrl (t.probeAt x n + j)).toNat < 0x80) (reg m .rbx)
  val : (reg m .rbx).toNat = v

/-- **A bucket for the key**, at `2546`. -/
structure Sl (m : MachineData) : Prop where
  hs : ∃ σ s, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) ((192, s) :: px P K) m ∧ SlotOk t s.toNat
  kr : Kr ctrl P K m
  rdx : reg m .rdx = BitVec.ofNat 64 t.mask

/-- **The key is there**, at `2538`. -/
structure Fd (m : MachineData) : Prop where
  hs : ∃ σ, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (px P K) m
  rbp : reg m .rbp = K.l
  r14 : reg m .r14 = P.q + BitVec.ofNat 64 (8 * K.i)

end

/-- **The probe's end.** -/
def PEnd [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (P : Pm)
    (K : Ky) (ctrl : BitVec 64) (t : SetTab) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 2538) ∧ Fd rt S σ0 tb R m0 P K ctrl t st.data) ∨
    (st.pc = Host.addrOf (k + 2546) ∧ Sl rt S σ0 tb R m0 P K ctrl t st.data)

end

public section

/-! ## Values -/

theorem Pr0.step {t : SetTab} {x N n : Nat} (h : Pr0 t x N) (hn : n ≤ N)
    (hno : ∀ j < 16, t.ctrl (t.probeAt x n + j) ≠ ctrlEmpty) : n + 1 ≤ N := by
  refine Nat.lt_of_le_of_ne hn fun e ↦ ?_
  obtain ⟨j, hj, hc⟩ := h.hE
  rw [← e] at hc
  exact hno j hj hc

/-- A group without a special byte has no `EMPTY` one. -/
theorem no_empty' {f : Nat → UInt8} (h : ∀ j < 16, (f j).toNat < 0x80) : ∀ j < 16, f j ≠ ctrlEmpty := fun j hj e ↦ by
  have := h j hj
  rw [e] at this
  exact empty_not_full this

/-- The bucket of the first special byte. -/
theorem slot_new {t : SetTab} (h : SetOk t) (hm : t.mask < 2 ^ 60) {pos : Nat} (hp : pos ≤ t.mask) {y : BitVec 64}
    (hy : Specials (fun j ↦ t.ctrl (pos + j)) y) (h0 : y.toNat ≠ 0) :
    SlotOk t ((BitVec.ofNat 64 pos + UnOp.apply .ctz .W32 y) &&& BitVec.ofNat 64 t.mask).toNat := by
  obtain ⟨j, hj, hj16, hjs, -⟩ := hy.first h0
  have h1 := slot_of h hp hj16 hjs
  have h2 : (pos + j) &&& t.mask ≤ t.mask := Nat.and_le_right
  rwa [← ofNat_self (UnOp.apply .ctz .W32 y), hj, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega), nlit (by omega)]

/-- The next stride. -/
theorem stride_next (n : Nat) : BitVec.ofNat 64 16 + BitVec.ofNat 64 (16 * n) = BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem pos_next {t : SetTab} {x n : Nat} (hm : t.mask < 2 ^ 60) (hn : 16 * n ≤ t.mask) :
    (BitVec.ofNat 64 16 + (BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 (t.probeAt x n))) &&& BitVec.ofNat 64 t.mask =
      BitVec.ofNat 64 (t.probeAt x (n + 1)) := by
  have h1 := probeAt_le t x n
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega)]
  show _ = BitVec.ofNat 64 ((t.probeAt x n + 16 * n + 16) &&& t.mask)
  rw [show 16 + (16 * n + t.probeAt x n) = t.probeAt x n + 16 * n + 16 by omega]

/-- `-24` times a bucket. -/
theorem neg24_eval [Kraken.Labels] {env : Env} (s : Sym) :
    (neg24 s).eval env = -BitVec.ofNat 64 (24 * (s.eval env).toNat) := by
  simp only [neg24, addS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  generalize s.eval env = z
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits]
  omega

/-- A bucket's end. -/
theorem bucket_end {ctrl : BitVec 64} {t : SetTab} {i : Nat} (h : i ≤ t.mask) :
    ctrl + -BitVec.ofNat 64 (24 * i) =
      oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) + BitVec.ofInt 64 24 := by
  rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add, ← BitVec.sub_eq_add_neg]
  conv => lhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
  rw [add_sub_ofNat (by omega)]
  congr 2
  omega

theorem Kr.next {ctrl : BitVec 64} {P : Pm} {K : Ky} {m m1 : MachineData} (h : Kr ctrl P K m)
    (hr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg m1 r = reg m r) : Kr ctrl P K m1 :=
  ⟨(hr _ (by simp)).trans h.rbp, (hr _ (by simp)).trans h.r12, by rw [hr .r13 (by simp)]; exact h.r13,
    (hr _ (by simp)).trans h.r14⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 m : MachineData}
  {P : Pm} {K : Ky} {ctrl : BitVec 64} {t : SetTab} {x n : Nat} {s g g' : BitVec 64}

/-- The state before the next group. -/
theorem to_nx (hs : Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (tx P K g g') m) (hn : 16 * n ≤ t.mask) {e : BitVec 64}
    (w2 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 240) 8 e.toNat) (he : e = BitVec.ofNat 64 (16 * (n + 1)))
    (w1 : WordAt m.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 192) 8 s.toNat) (htag : TagOk g g')
    (hf : reg m .rcx = 1#64 → SlotOk t s.toNat) (hk : Kr ctrl P K m) (hd : reg m .rdx = BitVec.ofNat 64 t.mask)
    (h15 : reg m .r15 = BitVec.ofNat 64 16 + (BitVec.ofNat 64 (16 * n) + BitVec.ofNat 64 (t.probeAt x n))) :
    Nx rt S σ0 tb R m0 P K ctrl t x (n + 1) m := by
  subst he
  exact ⟨⟨σ, s, g, g', (hs.add w2).add w1, htag, hf⟩, hk, hd, by rw [h15]; exact pos_next hs.small.1 hn⟩

/-- A group of the table, as a walk's range: its window and its bytes. -/
theorem grp_rd {Lx : List Blk} {ex : List (Nat × BitVec 64)} (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex m)
    (he : Ent rt S σ0 tb m0) (h0 : t.mask ≠ 0) {pos : Nat} (hp : pos ≤ t.mask) :
    Win S m0 m (ctrl + BitVec.ofNat 64 pos, 16) ∧ ∀ ret : BitVec 64,
      GrpAt (cenv m0 [] [(ctrl + BitVec.ofNat 64 pos, 16)] m ret) 1 fun j ↦ t.ctrl (pos + j) := by
  have hlt := h.lt h0
  have ea : ctrl + BitVec.ofNat 64 pos = oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + pos) := by
    rw [← addr_add, ← ctrl_eq]
  refine ⟨?_, fun ret j hj ↦ ?_⟩
  · rw [ea]
    exact h.cr.blkWin he (h.mem h0) (by decide) (by omega) (by omega)
  · rw [Env.base_eq (n := 16) rfl, ea, addr_add, Nat.add_assoc]
    exact (h.tab h0).1.ctrlB _ (by omega)

theorem TagOk.load {Lx : List Blk} {ex : List (Nat × BitVec 64)} (h : Hs rt S σ0 tb R m0 8 σ ctrl t Lx ex m)
    (hg : TagOk g g') (h1 : (728, g) ∈ ex) (h2 : (736, g') ∈ ex) {Rs : List Blk} {ret : BitVec 64} :
    ∃ y : UInt8, y.toNat < 0x80 ∧ Grp ((Sym.load 0 728 8).eval (cenv m0 [] Rs m ret))
      ((Sym.load 0 736 8).eval (cenv m0 [] Rs m ret)) fun _ ↦ y := by
  rw [h.load h1, h.load h2]
  exact hg

/-- A group without special bytes, as `testl` checks its mask. -/
theorem spec_none {env : Env} {a b : Sym} {f : Nat → UInt8} (hf : Grp (a.eval env) (b.eval env) f)
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (movmskB 16 [a, b]) (movmskB 16 [a, b])) (.lit 0)).eval env = true) :
    ∀ j < 16, f j ≠ ctrlEmpty :=
  no_empty' ((special_bits hf).none (of_decide_eq_true ((mask_zero (special_bits hf).1).symm.trans h)))

theorem spec_some {env : Env} {a b : Sym} {f : Nat → UInt8} (hf : Grp (a.eval env) (b.eval env) f)
    (h : (SBool.cmp .eq .W32 (.bin .and .W32 (movmskB 16 [a, b]) (movmskB 16 [a, b])) (.lit 0)).eval env = false) :
    ((movmskB 16 [a, b]).eval env).toNat ≠ 0 :=
  of_decide_eq_false ((mask_zero (special_bits hf).1).symm.trans h)

end

/-! ## The masks of a walk's leaves -/

/-- The mask of the bytes of `a, b` that are those of `c, d`. -/
abbrev eqM (a b c d : Sym) : Sym := movmskB 16 (cmpeqBLanes 2 [a, b] [c, d])

/-- `testl` of a mask with itself. -/
abbrev zC (s : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 s s) (.lit 0)

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R : List Blk} {m0 : MachineData}
  {P : Pm} {K : Ky} {ctrl : BitVec 64} {t : SetTab} {x N n v : Nat} {st : MachineState}

/-- **The first group**, from `2465`: the hash in R15. -/
theorem e2465_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (h0 : Pr0 t (reg st.data .r15).toNat N)
    (hH : Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (rex P K) st.data) (hbx : reg st.data .rbx = K.ks)
    (hbp : reg st.data .rbp = K.l) (h14 : reg st.data .r14 = P.q + BitVec.ofNat 64 (8 * K.i))
    (hpc : st.pc = Host.addrOf (k + 2465)) :
    Eventually (step1 Host.exe) (fun st' ↦ PEnd rt S k σ0 tb R m0 P K ctrl t st' ∨
      (st'.pc = Host.addrOf (k + 2535) ∧ 1 ≤ N ∧ Nx rt S σ0 tb R m0 P K ctrl t (reg st.data .r15).toNat 1 st'.data) ∨
      (st'.pc = Host.addrOf (k + 2486) ∧ reg st'.data .rdx = BitVec.ofNat 64 t.mask ∧
        ∃ v < 65536, Cd rt S σ0 tb R m0 P K ctrl t (reg st.data .r15).toNat 0 v st'.data)) st := by
  obtain ⟨x, hx⟩ : ∃ x, (reg st.data .r15).toNat = x := ⟨_, rfl⟩
  rw [hx] at h0 ⊢
  have hb := h0.big
  have hm := hH.small.1
  have hpos := probeAt_le t x 0
  obtain ⟨hwin, hgrp⟩ := grp_rd hH he hb hpos
  have hg := grp_reg (hgrp (Host.addrOf (k + 0)).toBitVec)
  have hsp := special_bits hg
  have e1 : (Sym.load 0 328 8).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec) = ctrl := hH.loadS (by simp)
  have e2 : (Sym.load 0 336 8).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.mask := hH.loadS (by simp)
  have e3 : (Sym.bin .and .W64 (.reg .r15) (.load 0 336 8)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0),
      16)] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (t.probeAt x 0) := by
    have hlt := (reg st.data .r15).isLt
    rw [and_eval, e2]
    show reg st.data .r15 &&& _ = BitVec.ofNat 64 (x &&& t.mask)
    rw [← ofNat_self (reg st.data .r15), hx, and_ofNat (by omega) (by omega)]
  have htag : TagOk (tagS.eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec)) (tagS.eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec)) := tag_grp
  have h13 : ((Sym.bin .shr .W64 (.reg .r15) (.lit 57)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0),
      16)] st.data (Host.addrOf (k + 0)).toBitVec)).toNat < 0x80 := by
    have hlt := (reg st.data .r15).isLt
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq (Rehash.shr57 (reg st.data .r15))) ?_
    omega
  -- The slot a leaf writes.
  have hslot : ((movmskB 16 [Sym.load 1 0 8, .load 1 8 8]).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0),
      16)] st.data (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 → SlotOk t ((Sym.bin .and .W64 (.bin .add .W64
        (.bin .and .W64 (.reg .r15) (.load 0 336 8)) (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8])))
        (.load 0 336 8)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] st.data
        (Host.addrOf (k + 0)).toBitVec)).toNat := fun h ↦ by
    rw [and_eval, add64, e3, e2]
    exact slot_new hH.ok hm hpos hsp h
  have hd1 : BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 * (0 + 1)) := rfl
  refine hH.step (j := 0) (ex' := rex P K) hp w2465 he hS [(ctrl + BitVec.ofNat 64 (t.probeAt x 0), 16)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hwin)
    trivial (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩
    ⟨frAl_ok he hS (by decide) rfl, frAl_ok he hS (by decide) rfl, trivial⟩
    [(0, 48, 56), (0, 192, 200), (0, 240, 248), (0, 304, 320), (0, 712, 744)] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := [744, 16, 248, 152, 200, 56, 64, 104]) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · rw [addS, add64, e1, e3]
  all_goals
    have hs1 := (((hH.leaf he h1 8 rfl).add (leaf_word h1 (o := 48) (.reg .rbx) (by decide +kernel) hbx
      (by decide))).add (leaf_word h1 (o := 736) tagS (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 728) tagS (by decide +kernel) rfl (by decide))
    have hkr : Kr ctrl P K st1.data := ⟨(h1.hm.regs .rbp (.reg .rbp) rfl).trans hbp,
      (h1.hm.regs .r12 (.load 0 328 8) rfl).trans e1, by
        rw [show reg st1.data .r13 = _ from h1.hm.regs .r13 (.bin .shr .W64 (.reg .r15) (.lit 57)) (by decide +kernel)]
        exact h13, (h1.hm.regs .r14 (.reg .r14) rfl).trans h14⟩
    have hrd : reg st1.data .rdx = BitVec.ofNat 64 t.mask := (h1.hm.regs .rdx (.load 0 336 8) rfl).trans e2
  · -- No byte is the key's, none is special.
    have hc := leaf_conds h1 [(zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), true),
      (zC (eqM (.load 1 0 8) (.load 1 8 8) tagS tagS), true)] (by decide +kernel)
    obtain ⟨s, hs⟩ := hs1.cr.anyWord he hS (o := 192) (by decide)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step (Nat.zero_le _) (spec_none hg hc.1), to_nx hs1 (Nat.zero_le _)
      (leaf_word h1 (o := 240) (.lit 16) (by decide +kernel) rfl (by decide)) hd1 hs htag (fun h ↦ absurd
        (show 0#64 = 1#64 from (h1.hm.regs .rcx (.lit 0) (by decide +kernel)).symm.trans h) (by decide)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .and .W64 (.reg .r15) (.load 0 336 8)))
      (by decide +kernel)).trans ?_
    rw [add64, e3]
    exact congrArg (BitVec.ofNat 64 16 + ·) (BitVec.zero_add _).symm
  · -- A slot, and an `EMPTY` byte.
    have hc := leaf_conds h1 [(.not (zC (eqM (.load 1 0 8) (.load 1 8 8) ones ones)), true),
      (zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), false), (zC (eqM (.load 1 0 8) (.load 1 8 8) tagS tagS), true)]
      (by decide +kernel)
    exact .done _ (.inl (.inr ⟨h1.pc, ⟨σ, _, (hs1.sub fun _ h ↦ .tail _ (.tail _ h)).add (leaf_word h1 (o := 192)
      (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.reg .r15) (.load 0 336 8))
        (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8]))) (.load 0 336 8)) (by decide +kernel) rfl (by decide)),
      hslot (spec_some hg hc.2.1)⟩, hkr, hrd⟩))
  · -- A slot, and no `EMPTY` byte.
    have hc := leaf_conds h1 [(.not (zC (eqM (.load 1 0 8) (.load 1 8 8) ones ones)), false),
      (zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), false), (zC (eqM (.load 1 0 8) (.load 1 8 8) tagS tagS), true)]
      (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step (Nat.zero_le _) (no_empty hg (not_false hc.1)), to_nx hs1
      (Nat.zero_le _) (leaf_word h1 (o := 240) (.lit 16) (by decide +kernel) rfl (by decide)) hd1
      (leaf_word h1 (o := 192) (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.reg .r15) (.load 0 336 8))
        (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8]))) (.load 0 336 8)) (by decide +kernel) rfl (by decide))
      htag (fun _ ↦ hslot (spec_some hg hc.2.1)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .and .W64 (.reg .r15) (.load 0 336 8)))
      (by decide +kernel)).trans ?_
    rw [add64, e3]
    exact congrArg (BitVec.ofNat 64 16 + ·) (BitVec.zero_add _).symm
  · -- A byte is the key's.
    have hc := leaf_conds h1 [(zC (eqM (.load 1 0 8) (.load 1 8 8) tagS tagS), false)] (by decide +kernel)
    obtain ⟨s, hs⟩ := hs1.cr.anyWord he hS (o := 192) (by decide)
    obtain ⟨y, hy, hgy⟩ := htag
    have hcd := cand_of hy hg hgy hc.1
    have hbx1 : reg st1.data .rbx = _ := h1.hm.regs .rbx (eqM (.load 1 0 8) (.load 1 8 8) tagS tagS) (by decide +kernel)
    refine .done _ (.inr (.inr ⟨h1.pc, hrd, _, ?_, ⟨⟨σ, s, _, _, 0#64, _, _, ((((((hs1.add
      (leaf_word h1 (o := 720) (.load 1 8 8) (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 712) (.load 1 0 8) (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 312) (.load 0 336 8) (by decide +kernel) e2 (by decide))).add
      (leaf_word h1 (o := 304) (.lit 0) (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 240) (.lit 0) (by decide +kernel) rfl (by decide))).add hs), ⟨y, hy, hgy⟩, hg,
      fun h ↦ absurd h (by decide)⟩, hkr, (h1.hm.regs .r15 (.bin .and .W64 (.reg .r15) (.load 0 336 8))
        (by decide +kernel)).trans e3, by rw [hbx1]; exact hcd, rfl⟩⟩))
    rw [hbx1]
    exact hcd.2.1

/-- **The next group**, from `2535`. -/
theorem e2535_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (h0 : Pr0 t x N) (hn : n ≤ N)
    (h : Nx rt S σ0 tb R m0 P K ctrl t x n st.data) (hpc : st.pc = Host.addrOf (k + 2535)) :
    Eventually (step1 Host.exe) (fun st' ↦ PEnd rt S k σ0 tb R m0 P K ctrl t st' ∨
      (st'.pc = Host.addrOf (k + 2535) ∧ n + 1 ≤ N ∧ Nx rt S σ0 tb R m0 P K ctrl t x (n + 1) st'.data) ∨
      (st'.pc = Host.addrOf (k + 2486) ∧ reg st'.data .rdx = BitVec.ofNat 64 t.mask ∧
        ∃ v < 65536, Cd rt S σ0 tb R m0 P K ctrl t x n v st'.data)) st := by
  obtain ⟨⟨σ, s, g, g', hH, htag, hfl⟩, hk, hdx, h15⟩ := h
  have hb := h0.big
  have hm := hH.small.1
  have hnm : 16 * n ≤ t.mask := by have := h0.hN; omega
  have hpos := probeAt_le t x n
  obtain ⟨hwin, hgrp⟩ := grp_rd hH he hb hpos
  have hg := grp_reg (hgrp (Host.addrOf (k + 0)).toBitVec)
  have hsp := special_bits hg
  have e2 : (Sym.reg .rdx).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.mask := hdx
  have e3 : (Sym.bin .and .W64 (.reg .r15) (.reg .rdx)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n),
      16)] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (t.probeAt x n) := by
    rw [and_eval, e2]
    exact h15
  have e4 : (Sym.load 0 240 8).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n), 16)] st.data
      (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (16 * n) := hH.load (.tail _ (.head _))
  have e5 : (Sym.bin .add .W64 (.lit 16) (.load 0 240 8)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n),
      16)] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (16 * (n + 1)) := by
    rw [add64, e4]
    exact stride_next n
  have hslot : ((movmskB 16 [Sym.load 1 0 8, .load 1 8 8]).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n),
      16)] st.data (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 → SlotOk t ((Sym.bin .and .W64 (.bin .add .W64
        (.bin .and .W64 (.reg .r15) (.reg .rdx)) (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8])))
        (.reg .rdx)).eval (cenv m0 [] [(ctrl + BitVec.ofNat 64 (t.probeAt x n), 16)] st.data
        (Host.addrOf (k + 0)).toBitVec)).toNat := fun h ↦ by
    rw [and_eval, add64, e3, e2]
    exact slot_new hH.ok hm hpos hsp h
  refine hH.step (j := 0) (ex' := tx P K g g') hp w2535 he hS [(ctrl + BitVec.ofNat 64 (t.probeAt x n), 16)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hwin)
    trivial (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩
    ⟨frAl_ok he hS (by decide) rfl, frAl_ok he hS (by decide) rfl, trivial⟩
    [(0, 192, 200), (0, 240, 248), (0, 304, 320), (0, 712, 728)] (by decide +kernel) rfl
    (fun _ h ↦ .tail _ (.tail _ h)) (os := 728 :: 736 :: osP) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · rw [addS, add64, e3]
    exact congrArg (· + BitVec.ofNat 64 (t.probeAt x n)) hk.r12
  all_goals
    have hs1 := hH.leaf he h1 8 rfl
    have hkr := hk.next (leaf_regs h1 [.rbp, .r12, .r13, .r14] (by decide +kernel))
    have hrd : reg st1.data .rdx = BitVec.ofNat 64 t.mask := (h1.hm.regs .rdx (.reg .rdx) rfl).trans hdx
  · -- An `EMPTY` byte, and a slot from before.
    have hf : reg st.data .rcx = 1#64 := of_decide_eq_true (eq64.symm.trans h1.hc.2.1)
    exact .done _ (.inl (.inr ⟨h1.pc, ⟨σ, s, (hs1.sub fun _ h ↦ .tail _ (.tail _ h)).add (leaf_kept h1 (o := 192)
      (by decide +kernel) (by decide) (hH.word (.head _))), hfl hf⟩, hkr, hrd⟩))
  · have hf : reg st.data .rcx = 1#64 := of_decide_eq_true (eq64.symm.trans h1.hc.2.1)
    have hc := leaf_conds h1 [(.not (zC (eqM (.load 1 0 8) (.load 1 8 8) ones ones)), false),
      (.cmp .eq .W64 (.reg .rcx) (.lit 1), true),
      (zC (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)), true)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (no_empty hg (not_false hc.1)), to_nx hs1 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _))) htag (fun _ ↦ hfl hf) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8)
      (.bin .and .W64 (.reg .r15) (.reg .rdx)))) (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl
  · have hc := leaf_conds h1 [(zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), true),
      (.cmp .eq .W64 (.reg .rcx) (.lit 1), false),
      (zC (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)), true)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (spec_none hg hc.1), to_nx hs1 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _))) htag (fun h ↦ absurd
        (show 0#64 = 1#64 from (h1.hm.regs .rcx (.lit 0) (by decide +kernel)).symm.trans h) (by decide)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8)
      (.bin .and .W64 (.reg .r15) (.reg .rdx)))) (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl
  · -- An `EMPTY` byte, and the slot from this group.
    have hc := leaf_conds h1 [(.not (zC (eqM (.load 1 0 8) (.load 1 8 8) ones ones)), true),
      (zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), false), (.cmp .eq .W64 (.reg .rcx) (.lit 1), false),
      (zC (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)), true)] (by decide +kernel)
    exact .done _ (.inl (.inr ⟨h1.pc, ⟨σ, _, (hs1.sub fun _ h ↦ .tail _ (.tail _ h)).add (leaf_word h1 (o := 192)
      (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.reg .r15) (.reg .rdx))
        (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8]))) (.reg .rdx)) (by decide +kernel) rfl (by decide)),
      hslot (spec_some hg hc.2.1)⟩, hkr, hrd⟩))
  · have hc := leaf_conds h1 [(.not (zC (eqM (.load 1 0 8) (.load 1 8 8) ones ones)), false),
      (zC (movmskB 16 [.load 1 0 8, .load 1 8 8]), false), (.cmp .eq .W64 (.reg .rcx) (.lit 1), false),
      (zC (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)), true)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (no_empty hg (not_false hc.1)), to_nx hs1 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_word h1 (o := 192) (.bin .and .W64 (.bin .add .W64 (.bin .and .W64 (.reg .r15) (.reg .rdx))
        (.un .ctz .W32 (movmskB 16 [.load 1 0 8, .load 1 8 8]))) (.reg .rdx)) (by decide +kernel) rfl (by decide))
      htag (fun _ ↦ hslot (spec_some hg hc.2.1)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8)
      (.bin .and .W64 (.reg .r15) (.reg .rdx)))) (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl
  · -- A byte is the key's.
    have hc := leaf_conds h1 [(zC (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)), false)]
      (by decide +kernel)
    obtain ⟨y, hy, hgy⟩ := htag.load hH (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.tail _ (.head _))))
      (Rs := [(ctrl + BitVec.ofNat 64 (t.probeAt x n), 16)]) (ret := (Host.addrOf (k + 0)).toBitVec)
    have hcd := cand_of hy hg hgy hc.1
    have hbx1 : reg st1.data .rbx = _ :=
      h1.hm.regs .rbx (eqM (.load 1 0 8) (.load 1 8 8) (.load 0 728 8) (.load 0 736 8)) (by decide +kernel)
    refine .done _ (.inr (.inr ⟨h1.pc, hrd, _, ?_, ⟨⟨σ, s, g, g', _, _, _, ((((((hs1.add
      (leaf_word h1 (o := 720) (.load 1 8 8) (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 712) (.load 1 0 8) (by decide +kernel) rfl (by decide))).add
      (leaf_word h1 (o := 312) (.reg .rdx) (by decide +kernel) e2 (by decide))).add
      (leaf_word h1 (o := 304) (.reg .rcx) (by decide +kernel) rfl (by decide))).add
      (leaf_kept h1 (o := 240) (by decide +kernel) (by decide) (hH.word (.tail _ (.head _))))).add
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _)))), htag, hg, hfl⟩, hkr,
      (h1.hm.regs .r15 (.bin .and .W64 (.reg .r15) (.reg .rdx)) (by decide +kernel)).trans e3,
      by rw [hbx1]; exact hcd, rfl⟩⟩))
    rw [hbx1]
    exact hcd.2.1

/-- **Another string**, from `2501`: the next byte of the group that is the key's, or the next group. -/
theorem e2501_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (h0 : Pr0 t x N) (hn : n ≤ N)
    (h : Cd rt S σ0 tb R m0 P K ctrl t x n v st.data) (hpc : st.pc = Host.addrOf (k + 2501)) :
    Eventually (step1 Host.exe) (fun st' ↦ PEnd rt S k σ0 tb R m0 P K ctrl t st' ∨
      (st'.pc = Host.addrOf (k + 2535) ∧ n + 1 ≤ N ∧ Nx rt S σ0 tb R m0 P K ctrl t x (n + 1) st'.data) ∨
      (st'.pc = Host.addrOf (k + 2486) ∧ reg st'.data .rdx = BitVec.ofNat 64 t.mask ∧
        ∃ v' < v, Cd rt S σ0 tb R m0 P K ctrl t x n v' st'.data)) st := by
  obtain ⟨⟨σ, s, g, g', f, gx, gy, hH, htag, hgr, hfl⟩, hk, h15, hcd, rfl⟩ := h
  have hm := hH.small.1
  have hnm : 16 * n ≤ t.mask := by have := h0.hN; omega
  have hpos := probeAt_le t x n
  have hg : Grp ((Sym.load 0 712 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec))
      ((Sym.load 0 720 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec))
      (fun j ↦ t.ctrl (t.probeAt x n + j)) := by
    rw [hH.load (x := gx) (by simp), hH.load (x := gy) (by simp)]
    exact hgr
  have hsp := special_bits hg
  have e2 : (Sym.load 0 312 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.mask :=
    hH.load (by simp)
  have e3 : (Sym.reg .r15).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 (t.probeAt x n) := h15
  have e4 : (Sym.load 0 240 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 (16 * n) := hH.load (.tail _ (.head _))
  have e5 : (Sym.bin .add .W64 (.lit 16) (.load 0 240 8)).eval (cenv m0 [] [] st.data
      (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 (16 * (n + 1)) := by
    rw [add64, e4]
    exact stride_next n
  have e6 : (Sym.load 0 304 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = f := hH.load (by simp)
  have hslot : ((movmskB 16 [Sym.load 0 712 8, .load 0 720 8]).eval (cenv m0 [] [] st.data
      (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 → SlotOk t ((Sym.bin .and .W64 (.bin .add .W64 (.reg .r15)
        (.un .ctz .W32 (movmskB 16 [.load 0 712 8, .load 0 720 8]))) (.load 0 312 8)).eval (cenv m0 [] [] st.data
        (Host.addrOf (k + 0)).toBitVec)).toNat := fun h ↦ by
    rw [and_eval, add64, e3, e2]
    exact slot_new hH.ok hm hpos hsp h
  refine hH.step (j := 0) (ex' := (304, f) :: (312, BitVec.ofNat 64 t.mask) :: (712, gx) :: (720, gy) :: tx P K g g') hp
    w2501 he hS [] hpc (by decide +kernel) rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial (fun _ h ↦ nomatch h)
    trivial ⟨frAl_ok he hS (by decide) rfl, frAl_ok he hS (by decide) rfl, trivial⟩ [(0, 192, 200), (0, 240, 248)]
    (by decide +kernel) rfl (fun _ h ↦ .tail _ (.tail _ h)) (os := 304 :: 312 :: 712 :: 720 :: 728 :: 736 :: osP) rfl
    (by decide +kernel) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_,
      fun st1 h1 ↦ ?_, trivial⟩
  all_goals
    have hs1 := hH.leaf he h1 8 rfl
    have hkr := hk.next (leaf_regs h1 [.rbp, .r12, .r13, .r14] (by decide +kernel))
    have hrd : reg st1.data .rdx = BitVec.ofNat 64 t.mask := (h1.hm.regs .rdx (.load 0 312 8) rfl).trans e2
    have hs2 := hs1.sub (ex' := tx P K g g') fun _ h ↦ .tail _ (.tail _ (.tail _ (.tail _ h)))
  · -- The next byte.
    have hc := leaf_conds h1 [(zBOf .rbx, true)] (by decide +kernel)
    obtain ⟨g1, g2⟩ := hcd.next (r := .rbx) hc.1
    have hbx1 : reg st1.data .rbx = _ := h1.hm.regs .rbx (clrLowOf .rbx) (by decide +kernel)
    exact .done _ (.inr (.inr ⟨h1.pc, hrd, _, by rw [hbx1]; exact g2, ⟨⟨σ, s, g, g', f, gx, gy, (hs1.add
      (leaf_kept h1 (o := 240) (by decide +kernel) (by decide) (hH.word (.tail _ (.head _))))).add
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _))), htag, hgr, hfl⟩, hkr,
      (h1.hm.regs .r15 (.reg .r15) rfl).trans h15, by rw [hbx1]; exact g1, rfl⟩⟩))
  · have hf : f = 1#64 := e6.symm.trans (of_decide_eq_true (eq64.symm.trans h1.hc.2.1))
    exact .done _ (.inl (.inr ⟨h1.pc, ⟨σ, s, (hs2.sub fun _ h ↦ .tail _ (.tail _ h)).add (leaf_kept h1 (o := 192)
      (by decide +kernel) (by decide) (hH.word (.head _))), hfl hf⟩, hkr, hrd⟩))
  · have hf : f = 1#64 := e6.symm.trans (of_decide_eq_true (eq64.symm.trans h1.hc.2.1))
    have hc := leaf_conds h1 [(.not (zC (eqM (.load 0 712 8) (.load 0 720 8) ones ones)), false),
      (.cmp .eq .W64 (.load 0 304 8) (.lit 1), true), (zBOf .rbx, false)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (no_empty hg (not_false hc.1)), to_nx hs2 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _))) htag (fun _ ↦ hfl hf) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8) (.reg .r15)))
      (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl
  · have hc := leaf_conds h1 [(zC (movmskB 16 [.load 0 712 8, .load 0 720 8]), true),
      (.cmp .eq .W64 (.load 0 304 8) (.lit 1), false), (zBOf .rbx, false)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (spec_none hg hc.1), to_nx hs2 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_kept h1 (o := 192) (by decide +kernel) (by decide) (hH.word (.head _))) htag (fun h ↦ absurd
        (show 0#64 = 1#64 from (h1.hm.regs .rcx (.lit 0) (by decide +kernel)).symm.trans h) (by decide)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8) (.reg .r15)))
      (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl
  · have hc := leaf_conds h1 [(.not (zC (eqM (.load 0 712 8) (.load 0 720 8) ones ones)), true),
      (zC (movmskB 16 [.load 0 712 8, .load 0 720 8]), false), (.cmp .eq .W64 (.load 0 304 8) (.lit 1), false),
      (zBOf .rbx, false)] (by decide +kernel)
    exact .done _ (.inl (.inr ⟨h1.pc, ⟨σ, _, (hs2.sub fun _ h ↦ .tail _ (.tail _ h)).add (leaf_word h1 (o := 192)
      (.bin .and .W64 (.bin .add .W64 (.reg .r15) (.un .ctz .W32 (movmskB 16 [.load 0 712 8, .load 0 720 8])))
        (.load 0 312 8)) (by decide +kernel) rfl (by decide)), hslot (spec_some hg hc.2.1)⟩, hkr, hrd⟩))
  · have hc := leaf_conds h1 [(.not (zC (eqM (.load 0 712 8) (.load 0 720 8) ones ones)), false),
      (zC (movmskB 16 [.load 0 712 8, .load 0 720 8]), false), (.cmp .eq .W64 (.load 0 304 8) (.lit 1), false),
      (zBOf .rbx, false)] (by decide +kernel)
    refine .done _ (.inr (.inl ⟨h1.pc, h0.step hn (no_empty hg (not_false hc.1)), to_nx hs2 hnm
      (leaf_word h1 (o := 240) (.bin .add .W64 (.lit 16) (.load 0 240 8)) (by decide +kernel) rfl (by decide)) e5
      (leaf_word h1 (o := 192) (.bin .and .W64 (.bin .add .W64 (.reg .r15)
        (.un .ctz .W32 (movmskB 16 [.load 0 712 8, .load 0 720 8]))) (.load 0 312 8)) (by decide +kernel) rfl
        (by decide)) htag (fun _ ↦ hslot (spec_some hg hc.2.1)) hkr hrd ?_⟩))
    refine (h1.hm.regs .r15 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.load 0 240 8) (.reg .r15)))
      (by decide +kernel)).trans ?_
    rw [add64, add64, e3, e4]
    rfl

/-- **A byte that is the key's**, from `2486`: its bucket's string is compared with the key. -/
theorem e2486_run (hp : NativeRustcX64.Placed code k) (hcmp : BcmpSpecDf S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (h0 : Pr0 t x N) (h : Cd rt S σ0 tb R m0 P K ctrl t x n v st.data)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 t.mask) (hpc : st.pc = Host.addrOf (k + 2486)) :
    Eventually (step1 Host.exe) (fun st' ↦ PEnd rt S k σ0 tb R m0 P K ctrl t st' ∨
      (st'.pc = Host.addrOf (k + 2501) ∧ Cd rt S σ0 tb R m0 P K ctrl t x n v st'.data)) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "bcmp" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨⟨σ, s, g, g', f, gx, gy, hH, htag, hgr, hfl⟩, hk, h15, hcd, hv⟩ := h
  have hb := h0.big
  have hm := hH.small.1
  have hlt := hH.lt hb
  have hpos := probeAt_le t x n
  obtain ⟨j, hj, hj16, hjf⟩ := hcd.first
  obtain ⟨i, hi⟩ : ∃ i, (t.probeAt x n + j) &&& t.mask = i := ⟨_, rfl⟩
  have him : i ≤ t.mask := hi ▸ Nat.and_le_right
  have hif : t.Full i := hi ▸ full_of hH.ok hpos hj16 hjf
  obtain ⟨w0, w8, w16, hle⟩ := (hH.tab hb).1.elems i (by omega) hif
  have hidx : ∀ {Rs : List Blk} {ret : BitVec 64}, idxS.eval (cenv m0 [] Rs st.data ret) = BitVec.ofNat 64 i :=
    fun {Rs ret} ↦ by
    rw [idxS, and_eval, addS, add64]
    show (reg st.data .r15 + UnOp.apply .ctz .W32 (reg st.data .rbx)) &&& reg st.data .rdx = _
    rw [h15, hdx, ← ofNat_self (UnOp.apply .ctz .W32 (reg st.data .rbx)), hj, ← BitVec.ofNat_add,
      and_ofNat (by omega) (by omega), hi]
  -- The string's block is one of the set's.
  have hstr : ∀ b ∈ bufBlk (t.key i).ptr (t.key i).cap, b ∈ strB t t.fullList ++ (setBlk ctrl t ++ K.L P) :=
    fun b hb ↦ List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by
      rw [← rest_zero]
      exact mem_rest.mpr ⟨him, hif, Nat.zero_le _⟩, hb⟩)
  have hb1 : ∀ {ret : BitVec 64}, (cenv m0 [] [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24),
      (gotAddr "bcmp", 8)] st.data ret).base 1 = oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) :=
    fun {_} ↦ Env.base_eq (n := 24) rfl
  -- What a comparison that fails leads to.
  have again : ∀ {st1 : MachineState}, st1.pc = Host.addrOf (k + 2501) → (∃ σ, Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P)
      (cx P K g g' s (BitVec.ofNat 64 (16 * n)) f (BitVec.ofNat 64 t.mask) gx gy) st1.data) →
      (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15, .rbx], reg st1.data r = reg st.data r) →
      Cd rt S σ0 tb R m0 P K ctrl t x n v st1.data := fun _ ⟨σ, h⟩ hr ↦
    ⟨⟨σ, s, g, g', f, gx, gy, h, htag, hgr, hfl⟩,
      hk.next fun r hr' ↦ hr r (List.mem_append_left [Reg64.r15, Reg64.rbx] hr'),
      (hr .r15 (by simp)).trans h15, by rw [hr .rbx (by simp)]; exact hcd, by rw [hr .rbx (by simp)]; exact hv⟩
  refine hH.step (j := 2499) (ex' := cx P K g g' s (BitVec.ofNat 64 (16 * n)) f (BitVec.ofNat 64 t.mask) gx gy) hp w2486
    he hS1 [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24), (gotAddr "bcmp", 8)] hpc
    (by decide +kernel) rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ ?_) ⟨rfl, trivial⟩ (fun w hw ↦ ?_) ⟨?_, trivial⟩
    trivial [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h)
    (os := 192 :: 240 :: 304 :: 312 :: 712 :: 720 :: 728 :: 736 :: osP) rfl (by decide +kernel)
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hH.cr.blkWin he (hH.mem hb) (by decide) (by omega) (by omega)
    · rw [List.mem_singleton] at hr
      subst hr
      exact slot_win he.pre hH.cr.body.at_ hl
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hH.cr.body.at_ hl
  · show (addS (.reg .r12) (neg24 idxS)).eval _ = _ + BitVec.ofInt 64 24
    rw [addS, add64, neg24_eval, hidx, nlit (by omega), hb1]
    exact (congrArg (· + -BitVec.ofNat 64 (24 * i)) hk.r12).trans (bucket_end him)
  · -- Another length.
    exact .done _ (.inr ⟨h1.pc, again h1.pc ⟨σ, hH.leaf he h1 8 rfl⟩
      (leaf_regs h1 [.rbp, .r12, .r13, .r14, .r15, .rbx] (by decide +kernel))⟩)
  · have hH1 := hH.leaf he h1 0 rfl
    have hlen : K.l.toNat = (t.key i).len := by
      have h2 : reg st.data .rbp = (Sym.load 1 16 8).eval _ :=
        of_decide_eq_true (eq64.symm.trans (not_false h1.hc.1))
      have h3 : K.l = BitVec.ofNat 64 (t.key i).len :=
        hk.rbp.symm.trans (h2.trans (load_word (by rw [hb1]) w16))
      rw [h3, nlit (word_lt w16)]
    have adi : reg st1.data .rdi = K.ks := (h1.hm.regs .rdi (.load 0 48 8) rfl).trans (hH.load (by simp))
    have asi : reg st1.data .rsi = (t.key i).ptr := (h1.hm.regs .rsi (.load 1 8 8) rfl).trans
      ((load_word (by rw [hb1]) w8).trans (ofNat_self _))
    have adx : reg st1.data .rdx = K.l := (h1.hm.regs .rdx (.reg .rbp) rfl).trans hk.rbp
    have r1 := buf_rd hH1.cr (p := K.ks) (n := K.l.toNat) (cap := K.l.toNat)
      (fun b hb ↦ mem_besides (List.mem_append_left _ hb)) (Nat.le_refl _)
    have r2 := buf_rd hH1.cr (p := (t.key i).ptr) (n := K.l.toNat) hstr (by rw [hlen]; exact hle)
    have hcp := hH1.cr.callPre he hS
    refine Eventually.bind (hcmp.call_keeps h1.pc.1 (by
      unfold BcmpPre
      simp only [adi, asi, adx]
      exact ⟨hcp.1.1, r1.1, r2.1, r1.2, r2.2⟩) (by call_rule hcp.2.1)) fun st2 ⟨⟨g1, g2, _, g4, g5⟩, g6⟩ ↦ ?_
    have hH2 := hH1.quiet he hS (eff_scratch hcp ⟨g4, g5⟩ (g6.trans hcp.2.1)) g2
      (os := 192 :: 240 :: 304 :: 312 :: 712 :: 720 :: 728 :: 736 :: osP) rfl (by decide +kernel)
    have hr2 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15, .rbx], reg st2.data r = reg st.data r := fun r hr ↦
      (g5.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
        (leaf_regs h1 [.rbp, .r12, .r13, .r14, .r15, .rbx] (by decide +kernel) r hr)
    refine hH2.step (j := 0) (ex' := cx P K g g' s (BitVec.ofNat 64 (16 * n)) f (BitVec.ofNat 64 t.mask) gx gy) hp w2499
      he hS1 [] (g1.trans h1.pc.2) (by decide +kernel) rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial
      (fun _ h ↦ nomatch h) trivial trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
      (os := 192 :: 240 :: 304 :: 312 :: 712 :: 720 :: 728 :: 736 :: osP) rfl (by decide +kernel)
      ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    all_goals
      have hr3 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15, .rbx], reg st3.data r = reg st.data r := fun r hr ↦
        (leaf_regs h3 [.rbp, .r12, .r13, .r14, .r15, .rbx] (by decide +kernel) r hr).trans (hr2 r hr)
    · exact .done _ (.inl (.inl ⟨h3.pc, ⟨σ, (hH2.leaf he h3 8 rfl).sub fun _ h ↦ .tail _ (.tail _ (.tail _ (.tail _
        (.tail _ (.tail _ (.tail _ (.tail _ h)))))))⟩, (hr3 .rbp (by simp)).trans hk.rbp,
        (hr3 .r14 (by simp)).trans hk.r14⟩))
    · exact .done _ (.inr ⟨h3.pc, again h3.pc ⟨σ, hH2.leaf he h3 8 rfl⟩ hr3⟩)

/-! ## The probe -/

/-- The loop's states and their measure. -/
def PI (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData) (P : Pm) (K : Ky)
    (ctrl : BitVec 64) (t : SetTab) (x N μ : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 2535) ∧ ∃ n ≤ N, μ = (N - n) * 131072 + 65536 ∧
      Nx rt S σ0 tb R m0 P K ctrl t x n st.data) ∨
    (st.pc = Host.addrOf (k + 2486) ∧ reg st.data .rdx = BitVec.ofNat 64 t.mask ∧ ∃ n ≤ N, ∃ v < 65536,
      μ = (N - n) * 131072 + v ∧ Cd rt S σ0 tb R m0 P K ctrl t x n v st.data)

/-- **The probe**, from `2465`: the key is there, or a bucket for it is found. -/
theorem probe_run (hp : NativeRustcX64.Placed code k) (hcmp : BcmpSpecDf S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hroom : 1 ≤ t.growth) (hH : Hs rt S σ0 tb R m0 8 σ ctrl t (K.L P) (rex P K) st.data)
    (hbx : reg st.data .rbx = K.ks) (hbp : reg st.data .rbp = K.l)
    (h14 : reg st.data .r14 = P.q + BitVec.ofNat 64 (8 * K.i)) (hpc : st.pc = Host.addrOf (k + 2465)) :
    Eventually (step1 Host.exe) (PEnd rt S k σ0 tb R m0 P K ctrl t) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨x, hx⟩ : ∃ x, (reg st.data .r15).toNat = x := ⟨_, rfl⟩
  obtain ⟨N, hN, hE⟩ := probe_empty hH.ok x
  have h0 : Pr0 t x N := ⟨by have := mask_pos hH.ok hroom; omega, hN, hE⟩
  refine Eventually.bind (e2465_run hp he hS1 (N := N) (by rw [hx]; exact h0) hH hbx hbp h14 hpc) fun st1 h1 ↦ ?_
  rw [hx] at h1
  have step : ∀ μ s, PI rt S k σ0 tb R m0 P K ctrl t x N μ s → Eventually (step1 Host.exe) (fun s' ↦
      PEnd rt S k σ0 tb R m0 P K ctrl t s' ∨ ∃ μ' < μ, PI rt S k σ0 tb R m0 P K ctrl t x N μ' s') s := by
    rintro μ s (⟨hs, n, hn, rfl, h⟩ | ⟨hs, hd, n, hn, v, hv, rfl, h⟩)
    · refine (e2535_run hp he hS1 h0 hn h hs).mono fun s' h' ↦ ?_
      rcases h' with h' | ⟨g1, g2, g3⟩ | ⟨g1, g2, v, g3, g4⟩
      · exact .inl h'
      · exact .inr ⟨_, by omega, .inl ⟨g1, n + 1, g2, rfl, g3⟩⟩
      · exact .inr ⟨_, by omega, .inr ⟨g1, g2, n, hn, v, g3, rfl, g4⟩⟩
    · refine Eventually.bind (e2486_run hp hcmp he hS h0 h hd hs) fun s1 h1 ↦ ?_
      rcases h1 with h1 | ⟨g1, h1⟩
      · exact .done _ (.inl h1)
      refine (e2501_run hp he hS1 h0 hn h1 g1).mono fun s' h' ↦ ?_
      rcases h' with h' | ⟨g1, g2, g3⟩ | ⟨g1, g2, v', g3, g4⟩
      · exact .inl h'
      · exact .inr ⟨_, by omega, .inl ⟨g1, n + 1, g2, rfl, g3⟩⟩
      · exact .inr ⟨_, by omega, .inr ⟨g1, g2, n, hn, v', by omega, rfl, g4⟩⟩
  rcases h1 with h1 | ⟨g1, g2, g3⟩ | ⟨g1, g2, v, g3, g4⟩
  · exact .done _ h1
  · exact NativeRustcX64.Sym.loop _ step (.inl ⟨g1, 1, g2, rfl, g3⟩)
  · exact NativeRustcX64.Sym.loop _ step (.inr ⟨g1, g2, 0, Nat.zero_le _, v, g3, rfl, g4⟩)

end

end

end ProverAsm.Runtime.Topo.PerfCores.Siblings
