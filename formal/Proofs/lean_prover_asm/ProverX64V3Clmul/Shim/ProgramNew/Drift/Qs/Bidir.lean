module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Halves
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.WalksM
public import Elf.X64.Sym.ReplaceLow

/-!
# The small sort's merge

`bidirectional_merge`: `h` steps, each writes one entry at the output's front and one at its back, taken from the
halves' fronts and backs (`Front`, `Back`). `Mst`, its fixed data; `Put i j`, the output's entries before `i` and
from `j` on. An odd length leaves one entry, the front's next (`middle`). Then the fronts meet the backs, so the
panic for an order violation is dead, and the slice holds the merged entries (`Mst.done`): `bm_run`, from `bm` to `x`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

/-! ## The state -/

/-- **The merge's fixed data**: the halves sorted, in the scratch; the slice's entries around `cur`. -/
structure Mst (m0 : MachineData) (xs A cur B : List Ent) (l r : List Nat) (d : DataMem) : Prop where
  perm : (A ++ cur ++ B).Perm xs
  k : xs.length ≤ (reg m0 .rcx).toNat
  n32 : cur.length ≤ 32
  n2 : 2 ≤ cur.length
  hl : Run cur 0 (cur.length / 2) l
  hr : Run cur (cur.length / 2) (cur.length - cur.length / 2) r
  pl : Pos m0 cur d 0 l
  pr : Pos m0 cur d (cur.length / 2) r
  a : ElemsAt EntAt 32 d (reg m0 .rdi) A
  b : ElemsAt EntAt 32 d (reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + cur.length))) B

/-- The output's entries before `i` and from `j` on. -/
def Put (m0 : MachineData) (A cur : List Ent) (l r : List Nat) (i j : Nat) (d : DataMem) : Prop :=
  ∀ t < cur.length, (t < i ∨ j ≤ t) →
    EntAt d (reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + t))) (ent cur ((mrg cur l r).getD t 0))

/-- The merge's registers: the fronts, `a` and `b` entries taken; the backs, `a'` and `b'` left; the output's front
after `i` entries. -/
structure Mreg (m0 : MachineData) (A : List Ent) (h a b a' b' i : Nat) (g : Nat → BitVec 64) : Prop where
  e60 : g 60 = reg m0 .rdx + BitVec.ofNat 64 (32 * (h + b))
  e61 : g 61 = reg m0 .rdx + BitVec.ofNat 64 (32 * a)
  e62 : g 62 = reg m0 .rdx + BitVec.ofNat 64 (32 * a') + BitVec.ofNat 64 18446744073709551584
  e63 : g 63 = reg m0 .rdx + BitVec.ofNat 64 (32 * (h + b')) + BitVec.ofNat 64 18446744073709551584
  e64 : g 64 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + i))

/-- **The facts at `bi`**, `i` steps done. -/
def PBi (m0 : MachineData) (xs A cur B : List Ent) (l r : List Nat) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Mst m0 xs A cur B l r d.dmem ∧ i < cur.length / 2 ∧ Put m0 A cur l r i (cur.length - i) d.dmem ∧
    g 21 = BitVec.ofNat 64 cur.length ∧
    ∃ a b a' b', Front cur l r i a b ∧ Back cur l r (cur.length - i) a' b' ∧
      Mreg m0 A (cur.length / 2) a b a' b' i g ∧
      g 65 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + (cur.length - 1 - i))) ∧
      g 66 = BitVec.ofNat 64 (cur.length / 2 - i)

/-- **The facts at `bk`**, the front's entry written; its registers follow by the comparison's bits. -/
def PBk [Kraken.Labels] (m0 : MachineData) (xs A cur B : List Ent) (l r : List Nat) (i : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Mst m0 xs A cur B l r d.dmem ∧ i < cur.length / 2 ∧ Put m0 A cur l r (i + 1) (cur.length - i) d.dmem ∧
    g 21 = BitVec.ofNat 64 cur.length ∧
    ∃ a b a' b', Front cur l r (i + 1) a b ∧ Back cur l r (cur.length - i) a' b' ∧
      (∀ E : Env, E.vars = g →
        (add64 advR (.var 60)).eval E = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2 + b)) ∧
        (add64 advL (.var 61)).eval E = reg m0 .rdx + BitVec.ofNat 64 (32 * a)) ∧
      g 62 = reg m0 .rdx + BitVec.ofNat 64 (32 * a') + BitVec.ofNat 64 18446744073709551584 ∧
      g 63 = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2 + b')) + BitVec.ofNat 64 18446744073709551584 ∧
      g 64 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + i)) ∧
      g 65 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + (cur.length - 1 - i))) ∧
      g 66 = BitVec.ofNat 64 (cur.length / 2 - i)

/-- **The facts at `bo`**, the steps done. -/
def PBo (m0 : MachineData) (xs A cur B : List Ent) (l r : List Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Mst m0 xs A cur B l r d.dmem ∧ Put m0 A cur l r (cur.length / 2) (cur.length - cur.length / 2) d.dmem ∧
    g 21 = BitVec.ofNat 64 cur.length ∧
    ∃ a b a' b', Front cur l r (cur.length / 2) a b ∧ Back cur l r (cur.length - cur.length / 2) a' b' ∧
      Mreg m0 A (cur.length / 2) a b a' b' (cur.length / 2) g

/-- **The facts at `bp`**, an odd length: the middle entry, position `t` of the scratch; past it the fronts meet the
backs. -/
def PBp [Kraken.Labels] (m0 : MachineData) (xs A cur B : List Ent) (l r : List Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Mst m0 xs A cur B l r d.dmem ∧ Put m0 A cur l r (cur.length / 2) (cur.length / 2 + 1) d.dmem ∧
    (∃ t < cur.length, g 71 = reg m0 .rdx + BitVec.ofNat 64 (32 * t)) ∧
    EntAt d.dmem (g 71) (ent cur ((mrg cur l r).getD (cur.length / 2) 0)) ∧
    g 64 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + cur.length / 2)) ∧
    ∀ E : Env, E.vars = g → (add64 (shl5w (.var 69)) (.var 60)).eval E = g 63 ∧
      (add64 (shl5w (.var 70)) (.var 61)).eval E = g 62

theorem frameCut_bi : FrameCut bi := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_bk : FrameCut bk := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_bo : FrameCut bo := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_bp : FrameCut bp := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-! ## The bits -/

theorem low8_merge (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := setWidth_replaceLow x y

/-- `test %al, %al` of a byte set into AL. -/
theorem tst8 (x y : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x y)
    (BinOp.apply .merge .W8 x y)) (BitVec.ofNat 64 0) =
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 y y) (BitVec.ofNat 64 0) := by
  simp only [CmpOp.apply, BinOp.apply, low8_merge]

/-- `len`'s parity, as `test $1` of its low byte. -/
theorem parity (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.and_one_is_mod]
  omega

/-- `32` or `0`, from a comparison's bit in a byte. -/
theorem adv_bit (x : BitVec 64) (c : Bool) : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
    (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * if c = true then 1 else 0) := by
  have h : ∀ y : BitVec 64, UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x y) = UnOp.apply .trunc .W8 y := fun y => by
    simp only [UnOp.apply, BinOp.apply, low8_merge]
  rw [h]
  cases c <;> decide

/-- The same from the byte in the frame. -/
theorem adv_mem (c : Bool) : BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64
      (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))) (BitVec.ofNat 64 5) =
    BitVec.ofNat 64 (32 * if c = true then 1 else 0) := by
  cases c <;> decide

/-- `-32` or `0`, from the borrow; and the other way round. -/
theorem dec_bit (c : Bool) : BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 0)
    (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) =
    if c = true then BitVec.ofNat 64 18446744073709551584 else BitVec.ofNat 64 0 := by
  cases c <;> decide

theorem dec_bit' (c : Bool) : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615)
    (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) =
    if c = true then BitVec.ofNat 64 0 else BitVec.ofNat 64 18446744073709551584 := by
  cases c <;> decide

/-- `x = y`, on words. -/
theorem eq_self (x : BitVec 64) : CmpOp.apply .eq .W64 x x = true := by
  simp [CmpOp.apply]

/-- `32` added to an address less 32. -/
theorem up_m32 {y v : BitVec 64} (h : y = v + BitVec.ofNat 64 18446744073709551584) : BitVec.ofNat 64 32 + y = v := by
  rw [h, m32_eq, BitVec.add_comm, BitVec.add_assoc, BitVec.add_left_neg]
  exact BitVec.add_zero v

/-- An address less 32, past the first entry. -/
theorem dn_m32 {y v : BitVec 64} {a a1 : Nat}
    (h : y = v + BitVec.ofNat 64 (32 * a) + BitVec.ofNat 64 18446744073709551584) (h1 : a1 + 1 = a) :
    y = v + BitVec.ofNat 64 (32 * a1) := h.trans (m32_add (by omega))

section
variable {m0 : MachineData} {xs A cur B : List Ent} {l r : List Nat} {d d' : DataMem}

theorem Mst.len (h : Mst m0 xs A cur B l r d) : A.length + cur.length + B.length = xs.length := by
  have := h.perm.length_eq
  rwa [List.length_append, List.length_append] at this

theorem Mst.mlen (h : Mst m0 xs A cur B l r d) : (mrg cur l r).length = cur.length := by
  rw [mrg_length h.hl h.hr]
  omega

/-- **One entry of the output written**: the merge's data and the output's other entries kept. -/
theorem Mst.keep (h : Mst m0 xs A cur B l r d) {p : Nat} (hp : p < cur.length)
    (hk : Same m0 xs.length (reg m0 .rcx).toNat (32 * (A.length + p)) (32 * (A.length + p) + 32) 0 0 0 0 d d') :
    Mst m0 xs A cur B l r d' := by
  have hlen := h.len
  have hkk := h.k
  have h1 := h.hl.length
  have h2 := h.hr.length
  refine { h with
    pl := h.pl.keep hk (by omega) fun j _ _ => by omega,
    pr := h.pr.keep hk (by omega) fun j _ _ => by omega,
    a := ElemsAt.of_eq entAt_local h.a fun i hi => hk.v i (by omega) (.inl (by omega)),
    b := ElemsAt.of_eq entAt_local h.b fun i hi => ?_ }
  rw [addr_add]
  exact hk.v _ (by omega) (.inr (by omega))

/-- The output with one more entry. -/
theorem Put.add (hM : Mst m0 xs A cur B l r d) {i j i' j' p : Nat} (h : Put m0 A cur l r i j d)
    (hk : Same m0 xs.length (reg m0 .rcx).toNat (32 * (A.length + p)) (32 * (A.length + p) + 32) 0 0 0 0 d d')
    (hput : EntAt d' (reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + p))) (ent cur ((mrg cur l r).getD p 0)))
    (hij : ∀ t < cur.length, (t < i' ∨ j' ≤ t) → t = p ∨ t < i ∨ j ≤ t) : Put m0 A cur l r i' j' d' := by
  have hlen := hM.len
  intro t ht h1
  by_cases htp : t = p
  · rw [htp]
    exact hput
  · refine entAt_local _ _ _ _ (h t ht ((hij t ht h1).resolve_left htp)) fun x hx => ?_
    rw [addr_add]
    exact hk.v _ (by omega) (by omega)

/-- **The merge's end**: the slice holds a permutation of `xs`. -/
theorem Mst.done (h : Mst m0 xs A cur B l r d) {i j : Nat} (hp : Put m0 A cur l r i j d) (hij : j ≤ i) :
    ∃ ys : List Ent, ys.Perm xs ∧ ElemsAt EntAt 32 d (reg m0 .rdi) ys := by
  have hl := h.mlen
  refine ⟨A ++ (mrg cur l r).map (ent cur) ++ B, ?_, ?_⟩
  · exact (((mrg_ents h.hl h.hr (by omega)).append_left A).append_right B).trans h.perm
  · refine Kit.elems_append (Kit.elems_append h.a fun t ht => ?_) ?_
    · rw [List.length_map, hl] at ht
      have := hp t ht (by omega)
      rw [getD_eq' (by omega)] at this
      rw [List.getElem_map, off, off, addr_add, ← Nat.mul_add]
      exact this
    · rw [List.length_append, List.length_map, hl]
      exact h.b

/-- The first half's entry `t` in the scratch. -/
theorem Mst.getl (h : Mst m0 xs A cur B l r d) {t : Nat} (ht : t < cur.length / 2) :
    EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * t)) (ent cur (l.getD t 0)) := by
  have := h.pl t (by rw [h.hl.length]; exact ht)
  rwa [Nat.zero_add] at this

/-- The second half's entry `t` in the scratch. -/
theorem Mst.getr (h : Mst m0 xs A cur B l r d) {t : Nat} (ht : t < cur.length - cur.length / 2) :
    EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2 + t))) (ent cur (r.getD t 0)) :=
  h.pr t (by rw [h.hr.length]; exact ht)

/-- Two entries of the scratch and one of the slice, as windows. -/
theorem win3 (hlen : A.length + cur.length + B.length = xs.length) (hkk : xs.length ≤ (reg m0 .rcx).toNat)
    {t t' p : Nat} (ht : t < cur.length) (ht' : t' < cur.length) (hne : t ≠ t') (hp : p < cur.length) :
    (∀ w ∈ [(⟨true, 32 * t, 32⟩ : Win), ⟨true, 32 * t', 32⟩, ⟨false, 32 * (A.length + p), 32⟩], w.Ok m0 xs) ∧
      [(⟨true, 32 * t, 32⟩ : Win), ⟨true, 32 * t', 32⟩, ⟨false, 32 * (A.length + p), 32⟩].Pairwise Win.Dis := by
  constructor
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * t + 32 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * t' + 32 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + p) + 32 ≤ 32 * xs.length; omega⟩
  · refine List.Pairwise.cons (fun w hw => ?_) (List.pairwise_pair.mpr (.inl Bool.false_ne_true.symm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · refine .inr ?_
      show 32 * t + 32 ≤ 32 * t' ∨ 32 * t' + 32 ≤ 32 * t
      omega
    · exact .inl Bool.false_ne_true.symm

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs A cur B : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat} {l r : List Nat}

/-! ## Into the cuts -/

/-- **A leaf into `bi`.** -/
theorem to_bi (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {C : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (e18 : g 18 = gotAddr "memcpy") (hm : Match (C.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + bi.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' C bi 2 Sy (writable C) = true) (h17 : gOf σ' (C.envAt k g st.data) 17 = g 17)
    (h18 : gOf σ' (C.envAt k g st.data) 18 = g 18) {i : Nat}
    (hQ : PBi m0 xs A cur B l r i (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r i))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨hM, hi, -, -, a, b, a', b', ⟨hab, -⟩, -, ⟨e60, e61, -, -, e64⟩, -⟩ := id hQ
  have hlen := hM.len
  set g' := gOf σ' (C.envAt k g st.data)
  obtain ⟨hw, hdis⟩ := win3 (B := B) (t := cur.length / 2 + b) (t' := a) (p := i) hlen hM.k (by omega) (by omega)
    (by omega) (by omega)
  refine leafW hb hS hA hcA frameCut_bi rfl rfl (List.mem_singleton_self _) (ws := [_, _, _]) rfl hm hpc hok ?_ hw hdis
    (fun p hp => ?_) hQ
  · show [(g' 17, 152), (g' 18, 8), (g' 60, 32), (g' 61, 32), (g' 64, 32)] = _
    rw [h17, h18, e18, Kit.base17 hA, e60, e61, e64]
    rfl
  · have hal : bi.aliases = [(.var 60, 2, 0), (.var 61, 3, 0), (.var 64, 4, 0)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact al0 (j := 60) (n := 32) rfl rfl
    · exact al0 (j := 61) (n := 32) rfl rfl
    · exact al0 (j := 64) (n := 32) rfl rfl

/-! ## The steps -/

/-- **From `bm` to `bi`**: the merge's first step. -/
theorem bm_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ l r g',
      At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r 0)) g' st') st := by
  obtain ⟨-, -, -, -, -, hsm, hsl, ⟨l, hl, hpl⟩, ⟨r, hr, hpr⟩, e51⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlen := hsm.len
  have hrm := hsm.room
  have h32 := hsm.n32
  have h2 := hsm.n2
  have h1' := hl.length
  have h2' := hr.length
  set E := bm.envAt k g st.data with hE
  have hsh : (shl5 lenS).eval E = BitVec.ofNat 64 (32 * cur.length) := by
    show BinOp.apply .shl .W64 (g 21) (BitVec.ofNat 64 5) = _
    rw [hsm.n]
    exact shl5_ofNat (by omega)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wBm ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨l, r, _, to_bi hb hS hA frameCut_bm e18 hm hpc okBmBi rfl rfl ?_⟩, trivial⟩
  have hk := leaf_same hb hS hA frameCut_bm hm wFrM.1 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil
  have hsl' := hsl.keep hsm hk
  have hAB := Kit.elems_split (Kit.elems_split hsl').1
  refine ⟨⟨hsm.perm, hsm.k, h32, h2, hl, hr, hpl.keep hk (by omega) fun j _ _ => by omega,
    hpr.keep hk (by omega) fun j _ _ => by omega, hAB.1, ?_⟩, by omega, fun t ht h => by omega, hsm.n,
    0, 0, cur.length / 2, cur.length - cur.length / 2, front_zero cur l r, ?_, ⟨e51, ?_, ?_, ?_, hsm.c⟩, ?_, hsm.h⟩
  · have := (Kit.elems_split hsl').2
    rwa [List.length_append] at this
  · have := back_all hl hr
    rwa [show cur.length / 2 + (cur.length - cur.length / 2) = cur.length - 0 by omega] at this
  · exact e3.trans (BitVec.add_zero _).symm
  · show (add64 (.var 51) m32).eval E = _
    rw [ev_add64]
    show g 51 + BitVec.ofNat 64 18446744073709551584 = _
    rw [e51]
  · show (add64 (add64 (.var 3) (shl5 lenS)) m32).eval E = _
    rw [ev_add64, ev_add64, hsh]
    show g 3 + BitVec.ofNat 64 (32 * cur.length) + BitVec.ofNat 64 18446744073709551584 = _
    rw [e3, show cur.length / 2 + (cur.length - cur.length / 2) = cur.length by omega]
  · show (add64 m32 (add64 (shl5 lenS) curS)).eval E = _
    rw [ev_add64, ev_add64, hsh]
    show BitVec.ofNat 64 18446744073709551584 + (BitVec.ofNat 64 (32 * cur.length) + g 20) = _
    rw [add_c hsm.c (b := 32 * (A.length + cur.length)) (by omega)]
    exact (BitVec.add_comm _ _).trans (m32_add (by omega))

/-- **From `bi` to `bk`**: the output's front entry. -/
theorem bi_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r i)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 F (Out σ S m0) (Hv m0) bk (Pq rt σ S m0 bk (PBk m0 xs A cur B l r i)) g' st') st := by
  obtain ⟨-, -, -, -, -, hM, hi, hP, e21, a, b, a', b', hF, hB, ⟨e60, e61, e62, e63, e64⟩, e65, e66⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 := got18 hA rfl rfl
  have hlen := hM.len
  have hkk := hM.k
  have hn2 := hM.n2
  have hl1 := hM.hl.length
  have hr1 := hM.hr.length
  obtain ⟨hab, ha, hb0, -⟩ := id hF
  obtain ⟨hab', ha', hb', -⟩ := id hB
  set E := bi.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 60, 32) := rfl
  have r3 : E.regions[3]? = some (g 61, 32) := rfl
  have r4 : E.regions[4]? = some (g 64, 32) := rfl
  have xr := hM.getr (t := b) (by omega)
  rw [← e60] at xr
  have xl := hM.getl (t := a) (by omega)
  rw [← e61] at xl
  have hc : ltF.eval E = decide (kv cur (r.getD b 0) < kv cur (l.getD a 0)) :=
    lt_vals (key_eval r2 (at0 xr)) (key_eval r3 (at0 xl)) (entW xr).2.2.2 (entW xl).2.2.2
  obtain ⟨n1, n2⟩ := front_next' hM.hl hM.hr (by omega) hF (by omega) (by omega)
  -- a leaf with the output's entry `i` from region `r'`
  have go : ∀ {s : MachineState} {Sy : SState} {r' : Nat} {y : BitVec 64} {a1 b1 : Nat}, Match E Sy s.data →
      s.pc = Host.addrOf (k + bk.i) → edgeOkF 18 σBk bi bk 2 Sy (writable bi) = true →
      PutOk 4 0 (lds r' 0) Sy = true → writesWithin Sy [(0, 0, F), (4, 0, 32)] = true →
      E.regions[r']? = some (y, 32) → EntAt E.mem0 y (ent cur ((mrg cur l r).getD i 0)) → Front cur l r (i + 1) a1 b1 →
      b1 = b + (if ltF.eval E = true then 1 else 0) → a1 = a + (if (!ltF.eval E) = true then 1 else 0) →
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) bk (Pq rt σ S m0 bk (PBk m0 xs A cur B l r i)) g' s := by
    intro s Sy r' y a1 b1 hm hpc hok hput hw hr' hy hF' h1 h2
    have hk := leaf_same hb hS hA frameCut_bi hm hw (32 * (A.length + i)) (32 * (A.length + i) + 32) 0 0 0 0
      fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact lim_v (o := 32 * (A.length + i)) (sz := 32) (by show some (g 64, 32) = _; rw [e64]) (by omega) (by omega)
    have hput0 := ent_put hm r4 (by omega) hput (lds_eval hr' (at0 hy)) (entW hy)
    rw [add_c' (b := 32 * (A.length + i)) e64 (by omega)] at hput0
    have hQ : PBk m0 xs A cur B l r i (gOf σBk E) s.data := by
      refine ⟨hM.keep (by omega) hk, hi, hP.add hM hk hput0 fun t _ h => by omega, e21, a1, b1, a', b', hF',
        hB, fun E' hE' => ⟨?_, ?_⟩, e62, e63, e64, e65, e66⟩
      · rw [ev_add64]
        have h67 : E'.vars 67 = BinOp.apply .merge .W8 ((ld 2 24).eval E)
            (if ltF.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := congrFun hE' 67
        have h60 : (Sym.var 60).eval E' = g 60 := congrFun hE' 60
        have hadv : advR.eval E' = BitVec.ofNat 64 (32 * if ltF.eval E = true then 1 else 0) := by
          show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (E'.vars 67)))
            (BitVec.ofNat 64 5) = _
          rw [h67]
          exact adv_bit _ _
        rw [hadv, h60]
        exact add_c e60 (by omega)
      · rw [ev_add64]
        have h68 : E'.vars 68 = if (!ltF.eval E) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 :=
          congrFun hE' 68
        have h61 : (Sym.var 61).eval E' = g 61 := congrFun hE' 61
        have hadv : advL.eval E' = BitVec.ofNat 64 (32 * if (!ltF.eval E) = true then 1 else 0) := by
          show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8
            (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (E'.vars 68))))) (BitVec.ofNat 64 5) = _
          rw [h68]
          exact adv_mem _
        rw [hadv, h61]
        exact add_c e61 (by omega)
    have h62 := dn_m32 (a1 := a' - 1) e62 (by omega)
    have h63 := dn_m32 (a1 := cur.length / 2 + b' - 1) e63 (by omega)
    obtain ⟨hw3, hdis⟩ := win3 (B := B) (t := a' - 1) (t' := cur.length / 2 + b' - 1) (p := cur.length - 1 - i) hlen
      hM.k (by omega) (by omega) (by omega) (by omega)
    refine ⟨_, leafW hb hS hA frameCut_bi frameCut_bk rfl rfl (List.mem_singleton_self _) (ws := [_, _, _]) rfl hm hpc
      hok ?_ hw3 hdis (fun p hp => ?_) hQ⟩
    · show [(g 17, 152), (g 18, 8), (g 62, 32), (g 63, 32), (g 65, 32)] = _
      rw [e17, e18, h62, h63, e65]
      rfl
    · have hal : bk.aliases = [(.var 62, 2, 0), (.var 63, 3, 0), (.var 65, 4, 0)] := rfl
      rw [hal] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact al0 (j := 62) (n := 32) rfl rfl
      · exact al0 (j := 63) (n := 32) rfl rfl
      · exact al0 (j := 65) (n := 32) rfl rfl
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wBi ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hcd, hpc⟩ => .done _ ?_, fun s ⟨hm, hcd, hpc⟩ => .done _ ?_, trivial⟩
  · have h1 : ltF.eval E = true := hcd.1
    have h2 := h1
    rw [hc, decide_eq_true_eq] at h2
    obtain ⟨hF', hv⟩ := n1 h2
    exact go hm hpc okBiBk1 wBi_put.1 wBi_put.2.1 r2 (by rw [hv]; exact xr) hF' (by simp [h1]) (by simp [h1])
  · have h1 : ltF.eval E = false := hcd.1
    have h2 := h1
    rw [hc, decide_eq_false_iff_not] at h2
    obtain ⟨hF', hv⟩ := n2 h2
    exact go hm hpc okBiBk2 wBi_put.2.2.1 wBi_put.2.2.2 r3 (by rw [hv]; exact xl) hF' (by simp [h1])
      (by simp [h1])

/-- **From `bk`**: the output's back entry; then the next step (`bi`) or, after the last, `bo`. -/
theorem bk_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) bk (Pq rt σ S m0 bk (PBk m0 xs A cur B l r i)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (i + 1 < cur.length / 2 ∧ ∃ g',
        At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r (i + 1))) g' st') ∨
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) bo (Pq rt σ S m0 bo (PBo m0 xs A cur B l r)) g' st') st := by
  obtain ⟨-, -, -, -, -, hM, hi, hP, e21, a, b, a', b', hF, hB, hadv, e62, e63, e64, e65, e66⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have hlen := hM.len
  have hkk := hM.k
  have h32 := hM.n32
  have hn2 := hM.n2
  have hl1 := hM.hl.length
  have hr1 := hM.hr.length
  obtain ⟨hab', ha', hb', -⟩ := id hB
  set E := bk.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 62, 32) := rfl
  have r3 : E.regions[3]? = some (g 63, 32) := rfl
  have r4 : E.regions[4]? = some (g 65, 32) := rfl
  have xl := hM.getl (t := a' - 1) (by omega)
  rw [← dn_m32 (a1 := a' - 1) e62 (by omega)] at xl
  have xr := hM.getr (t := b' - 1) (by omega)
  rw [← dn_m32 (a1 := cur.length / 2 + (b' - 1)) e63 (by omega)] at xr
  have hc : ltK.eval E = decide (kv cur (r.getD (b' - 1) 0) < kv cur (l.getD (a' - 1) 0)) :=
    lt_vals (key_eval r3 (at0 xr)) (key_eval r2 (at0 xl)) (entW xr).2.2.2 (entW xl).2.2.2
  obtain ⟨n1, n2⟩ := back_next hM.hl hM.hr (by omega) hB (by omega) (by omega)
  have hlast : (SBool.cmp .eq .W64 (sub64 (.var 66) (.lit 1)) (.lit 0)).eval E = decide (i + 1 = cur.length / 2) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 66) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [e66, sub_ofNat (by omega), eq_ofNat (by omega) (by decide)]
    exact decide_eq_decide.mpr (by omega)
  -- the next step's registers
  have regs : ∀ {a1 b1 : Nat}, a1 + (if ltK.eval E = true then 1 else 0) = a' →
      b1 + (if ltK.eval E = true then 0 else 1) = b' →
      Mreg m0 A (cur.length / 2) a b a1 b1 (i + 1) (gOf σBn E) ∧
        gOf σBn E 66 = BitVec.ofNat 64 (cur.length / 2 - (i + 1)) ∧
        (i + 1 < cur.length / 2 →
          gOf σBn E 65 = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + (cur.length - 1 - (i + 1))))) := by
    intro a1 b1 h1 h2
    refine ⟨⟨(hadv E rfl).1, (hadv E rfl).2, ?_, ?_, ?_⟩, ?_, fun h => ?_⟩
    · show (add64 decL (.var 62)).eval E = _
      rw [ev_add64]
      have hd : decL.eval E = if ltK.eval E = true then BitVec.ofNat 64 18446744073709551584 else BitVec.ofNat 64 0 :=
        dec_bit _
      rw [hd]
      show _ + g 62 = _
      cases hk : ltK.eval E <;> rw [hk] at h1
      · obtain rfl : a1 = a' := h1
        rw [e62]
        exact BitVec.zero_add _
      · rw [dn_m32 (a1 := a1) e62 h1]
        exact BitVec.add_comm _ _
    · show (add64 decR (.var 63)).eval E = _
      rw [ev_add64]
      have hd : decR.eval E = if ltK.eval E = true then BitVec.ofNat 64 0 else BitVec.ofNat 64 18446744073709551584 :=
        dec_bit' _
      rw [hd]
      show _ + g 63 = _
      cases hk : ltK.eval E <;> rw [hk] at h2
      · have h2' : b1 + 1 = b' := h2
        rw [dn_m32 (a1 := cur.length / 2 + b1) e63 (by omega)]
        exact BitVec.add_comm _ _
      · obtain rfl : b1 = b' := h2
        rw [e63]
        exact BitVec.zero_add _
    · show (add64 (.lit 32) (.var 64)).eval E = _
      rw [ev_add64]
      exact add_c (show (Sym.var 64).eval E = _ from e64) (by omega)
    · show BinOp.apply .sub .W64 (g 66) (BitVec.ofNat 64 1) = _
      rw [e66, sub_ofNat (by omega), Nat.sub_sub]
    · show (add64 m32 (.var 65)).eval E = _
      rw [ev_add64]
      show BitVec.ofNat 64 18446744073709551584 + g 65 = _
      rw [e65]
      exact (BitVec.add_comm _ _).trans (m32_add (by omega))
  -- a leaf with the output's entry `n - 1 - i` from region `r'`
  have go : ∀ {s : MachineState} {Sy : SState} {r' : Nat} {y : BitVec 64} {a1 b1 : Nat}, Match E Sy s.data →
      PutOk 4 0 (lds r' 0) Sy = true → writesWithin Sy [(0, 0, F), (4, 0, 32)] = true →
      E.regions[r']? = some (y, 32) → EntAt E.mem0 y (ent cur ((mrg cur l r).getD (cur.length - i - 1) 0)) →
      Back cur l r (cur.length - i - 1) a1 b1 → a1 + (if ltK.eval E = true then 1 else 0) = a' →
      b1 + (if ltK.eval E = true then 0 else 1) = b' →
      ((SBool.cmp .eq .W64 (sub64 (.var 66) (.lit 1)) (.lit 0)).eval E = true ∧ s.pc = Host.addrOf (k + bo.i) ∧
          edgeOkF 18 σBn bk bo 2 Sy (writable bk) = true ∨
        (SBool.cmp .eq .W64 (sub64 (.var 66) (.lit 1)) (.lit 0)).eval E = false ∧ s.pc = Host.addrOf (k + bi.i) ∧
          edgeOkF 18 σBn bk bi 2 Sy (writable bk) = true) →
      (i + 1 < cur.length / 2 ∧ ∃ g',
        At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r (i + 1))) g' s) ∨
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) bo (Pq rt σ S m0 bo (PBo m0 xs A cur B l r)) g' s := by
    intro s Sy r' y a1 b1 hm hput hw hr' hy hB' h1 h2 h
    have hk := leaf_same hb hS hA frameCut_bk hm hw (32 * (A.length + (cur.length - 1 - i)))
      (32 * (A.length + (cur.length - 1 - i)) + 32) 0 0 0 0 fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact lim_v (o := 32 * (A.length + (cur.length - 1 - i))) (sz := 32) (by show some (g 65, 32) = _; rw [e65])
          (by omega) (by omega)
    have hput0 := ent_put hm r4 (by omega) hput (lds_eval hr' (at0 hy)) (entW hy)
    rw [add_c' (b := 32 * (A.length + (cur.length - 1 - i))) e65 (by omega),
      show cur.length - i - 1 = cur.length - 1 - i by omega] at hput0
    have hM' := hM.keep (by omega) hk
    obtain ⟨g1, g2, g3⟩ := regs h1 h2
    rcases h with ⟨hz, hpc, hok⟩ | ⟨hz, hpc, hok⟩ <;> rw [hlast] at hz
    · have hz' := of_decide_eq_true hz
      refine .inr ⟨_, leaf0 hb hS hA frameCut_bk frameCut_bo rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc hok
        rfl rfl e18 ⟨hM', hP.add hM hk hput0 fun t _ h => by omega, e21, a, b, a1, b1, ?_, ?_, ?_⟩⟩
      · rwa [hz'] at hF
      · rwa [show cur.length - i - 1 = cur.length - cur.length / 2 by omega] at hB'
      · rwa [hz'] at g1
    · have hz' := of_decide_eq_false hz
      refine .inl ⟨by omega, _, to_bi hb hS hA frameCut_bk e18 hm hpc hok rfl rfl ⟨hM', by omega,
        hP.add hM hk hput0 fun t _ h => by omega, e21, a, b, a1, b1, hF, ?_, g1, g3 (by omega), g2⟩⟩
      rwa [Nat.sub_sub] at hB'
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wBk ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hcd, hpc⟩ => .done _ ?_, fun s ⟨hm, hcd, hpc⟩ => .done _ ?_, fun s ⟨hm, hcd, hpc⟩ => .done _ ?_,
      fun s ⟨hm, hcd, hpc⟩ => .done _ ?_, trivial⟩
  · have h1 : ltK.eval E = true := hcd.2.1
    have h2 := h1
    rw [hc, decide_eq_true_eq] at h2
    obtain ⟨hB', hv⟩ := n1 h2
    exact go hm wBk_put.1 wBk_put.2.1 r2 (by rw [hv]; exact xl) hB' (by rw [h1]; exact Nat.sub_add_cancel (by omega))
      (by simp [h1]) (.inl ⟨hcd.1, hpc, okBkBo1⟩)
  · have h1 : ltK.eval E = true := hcd.2.1
    have h2 := h1
    rw [hc, decide_eq_true_eq] at h2
    obtain ⟨hB', hv⟩ := n1 h2
    exact go hm wBk_put.1 wBk_put.2.1 r2 (by rw [hv]; exact xl) hB' (by rw [h1]; exact Nat.sub_add_cancel (by omega))
      (by simp [h1]) (.inr ⟨hcd.1, hpc, okBkBi1⟩)
  · have h1 : ltK.eval E = false := hcd.2.1
    have h2 := h1
    rw [hc, decide_eq_false_iff_not] at h2
    obtain ⟨hB', hv⟩ := n2 h2
    exact go hm wBk_put.2.2.1 wBk_put.2.2.2 r3 (by rw [hv]; exact xr) hB' (by simp [h1])
      (by rw [h1]; exact Nat.sub_add_cancel (by omega)) (.inl ⟨hcd.1, hpc, okBkBo2⟩)
  · have h1 : ltK.eval E = false := hcd.2.1
    have h2 := h1
    rw [hc, decide_eq_false_iff_not] at h2
    obtain ⟨hB', hv⟩ := n2 h2
    exact go hm wBk_put.2.2.1 wBk_put.2.2.2 r3 (by rw [hv]; exact xr) hB' (by simp [h1])
      (by rw [h1]; exact Nat.sub_add_cancel (by omega)) (.inr ⟨hcd.1, hpc, okBkBi2⟩)

/-- **The steps**: from `bi` to `bo`. -/
theorem bi_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) :
    ∀ n i, cur.length / 2 - i = n → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 F (Out σ S m0) (Hv m0) bi (Pq rt σ S m0 bi (PBi m0 xs A cur B l r i)) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g',
        At2 k m0 F (Out σ S m0) (Hv m0) bo (Pq rt σ S m0 bo (PBo m0 xs A cur B l r)) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro i hn g st hA
    obtain ⟨-, -, -, -, -, -, hi, -⟩ := hA.p
    omega
  | succ n ih =>
    intro i hn g st hA
    refine Eventually.bind (bi_step hp hb hS hA) fun _ ⟨_, h⟩ => Eventually.bind (bk_step hp hb hS h) fun _ h => ?_
    rcases h with ⟨-, g', h⟩ | h
    · exact ih (i + 1) (by omega) h
    · exact .done _ h

/-! ## The end -/

/-- **From `bo`**: an even length's return, the fronts at the backs; an odd one's middle entry (`bp`). -/
theorem bo_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) bo (Pq rt σ S m0 bo (PBo m0 xs A cur B l r)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (XQ xs m0)) g' st') ∨
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) bp (Pq rt σ S m0 bp (PBp m0 xs A cur B l r)) g' st') st := by
  obtain ⟨-, -, -, -, -, hM, hP, e21, a, b, a', b', hF, hB, ⟨e60, e61, e62, e63, e64⟩⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 := got18 hA rfl rfl
  have hlen := hM.len
  have hkk := hM.k
  have h32 := hM.n32
  have hn2 := hM.n2
  have hl1 := hM.hl.length
  have hr1 := hM.hr.length
  obtain ⟨hs1, hs2, hs3⟩ := spaces hb
  obtain ⟨hab, ha, hb0, -⟩ := id hF
  obtain ⟨hab', ha', hb', -⟩ := id hB
  set E := bo.envAt k g st.data with hE
  have u62 : (add64 (.lit 32) (.var 62)).eval E = reg m0 .rdx + BitVec.ofNat 64 (32 * a') := by
    rw [ev_add64]
    exact up_m32 e62
  have u63 : (add64 (.lit 32) (.var 63)).eval E = reg m0 .rdx + BitVec.ofNat 64 (32 * (cur.length / 2 + b')) := by
    rw [ev_add64]
    exact up_m32 e63
  have hpar : (SBool.cmp .eq .W8 (.bin .and .W8 lenS (.lit 1)) (.lit 0)).eval E = decide (cur.length % 2 = 0) := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 21) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [parity, e21, ofNat_toNat' (by omega)]
  -- an even length: the fronts at the backs
  have even : cur.length % 2 = 0 → (SBool.cmp .eq .W64 (.var 61) (add64 (.lit 32) (.var 62))).eval E = true ∧
      (SBool.cmp .eq .W64 (.var 60) (add64 (.lit 32) (.var 63))).eval E = true := fun h => by
    rw [show cur.length - cur.length / 2 = cur.length / 2 by omega] at hB
    obtain ⟨m1, m2⟩ := ends_meet hM.hl hM.hr hF hB
    constructor
    · show CmpOp.apply .eq .W64 (g 61) ((add64 (.lit 32) (.var 62)).eval E) = _
      rw [u62, e61, m1]
      exact eq_self _
    · show CmpOp.apply .eq .W64 (g 60) ((add64 (.lit 32) (.var 63)).eval E) = _
      rw [u63, e60, m2]
      exact eq_self _
  have hk : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy [(0, 0, F)] = true →
      Same m0 xs.length (reg m0 .rcx).toNat (32 * (A.length + 0)) (32 * (A.length + 0) + 32) 0 0 0 0 st.data.dmem
        s.data.dmem ∧ Same m0 xs.length (reg m0 .rcx).toNat 0 0 0 0 0 0 st.data.dmem s.data.dmem :=
    fun hm hw => ⟨leaf_same hb hS hA frameCut_bo hm hw _ _ 0 0 0 0 fun w hw => absurd hw List.not_mem_nil,
      leaf_same hb hS hA frameCut_bo hm hw 0 0 0 0 0 0 fun w hw => absurd hw List.not_mem_nil⟩
  have keepP : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → writesWithin Sy [(0, 0, F)] = true →
      Mst m0 xs A cur B l r s.data.dmem ∧ ∀ {i j}, Put m0 A cur l r i j st.data.dmem →
        Put m0 A cur l r i j s.data.dmem := fun {s Sy} hm hw => by
    obtain ⟨k1, k2⟩ := hk hm hw
    refine ⟨hM.keep (by omega) k1, fun {i j} hp' t ht h => entAt_local _ _ _ _ (hp' t ht h) fun x hx => ?_⟩
    rw [addr_add]
    exact k2.v _ (by omega) (.inr (Nat.zero_le _))
  -- the first two leaves need the first half's front off its back's end
  have dead1 : (SBool.cmp .eq .W8 (.bin .and .W8 lenS (.lit 1)) (.lit 0)).eval E = true →
      (SBool.not (.cmp .eq .W64 (.var 61) (add64 (.lit 32) (.var 62)))).eval E = true → False := fun h1 h2 => by
    rw [hpar, decide_eq_true_eq] at h1
    rw [ev_not, (even h1).1] at h2
    exact absurd h2 (by decide)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wBo
    ⟨trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hcd, _⟩ => (dead1 hcd.2.2.1 hcd.2.1).elim, fun s ⟨_, hcd, _⟩ => (dead1 hcd.2.2.1 hcd.2.1).elim,
      fun s ⟨_, hcd, _⟩ => ?_, fun s ⟨hm, hcd, hpc⟩ => .done _ (.inl ?_), fun s ⟨hm, hcd, hpc⟩ => .done _ (.inr ?_),
      trivial⟩
  · -- the second half's front off its back's end
    exfalso
    have hev : (SBool.cmp .eq .W8 (.bin .and .W8 lenS (.lit 1)) (.lit 0)).eval E = true := hcd.2.2.1
    rw [hpar, decide_eq_true_eq] at hev
    have h1 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
        (BinOp.apply .merge .W8 (E.regs .rax) (if (!((SBool.cmp .eq .W64 (.var 60)
          (add64 (.lit 32) (.var 63))).eval E)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 (E.regs .rax) (if (!((SBool.cmp .eq .W64 (.var 60)
          (add64 (.lit 32) (.var 63))).eval E)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
        (BitVec.ofNat 64 0))) = true := hcd.1
    rw [(even hev).2, tst8] at h1
    exact absurd h1 (by decide)
  · -- the return
    have hev : (SBool.cmp .eq .W8 (.bin .and .W8 lenS (.lit 1)) (.lit 0)).eval E = true := hcd.2.2.1
    rw [hpar, decide_eq_true_eq] at hev
    obtain ⟨hM', hP'⟩ := keepP hm wFrM.2.2.1
    exact ⟨_, leaf0 hb hS hA frameCut_bo frameCut_x rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc
      okBoX2 rfl rfl e18 (hM'.done (hP' hP) (by omega))⟩
  · -- the middle entry
    have hodd : (SBool.cmp .eq .W8 (.bin .and .W8 lenS (.lit 1)) (.lit 0)).eval E = false := hcd.1
    rw [hpar, decide_eq_false_iff_not] at hodd
    obtain ⟨hM', hP'⟩ := keepP hm wFrM.2.2.2
    have hn : cur.length - cur.length / 2 = cur.length / 2 + 1 := by omega
    have hPm := hP' hP
    rw [hn] at hB hPm
    obtain ⟨m1, m2⟩ := middle hM.hl hM.hr hF hB (by omega)
    have hL : ltL.eval E = decide (a < a') := by
      show CmpOp.apply .ult .W64 (g 61) ((add64 (.lit 32) (.var 62)).eval E) = _
      rw [u62, e61, ProverAsm.Commit.X64.ult_toNat, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      exact decide_eq_decide.mpr (by omega)
    -- the middle entry's place in the scratch, and the fronts past it
    have mid : ∃ t < cur.length, gOf σBp E 71 = reg m0 .rdx + BitVec.ofNat 64 (32 * t) ∧
        EntAt s.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (32 * t)) (ent cur ((mrg cur l r).getD (cur.length / 2) 0)) ∧
        b + (if (!ltL.eval E) = true then 1 else 0) = b' ∧ a + (if ltL.eval E = true then 1 else 0) = a' := by
      have e71 : gOf σBp E 71 = if ltL.eval E = true then g 61 else g 60 := rfl
      rw [e71, hL]
      by_cases h : a < a'
      · obtain ⟨h1, h2, h3⟩ := m1 h
        refine ⟨a, by omega, ?_, by rw [h3]; exact hM'.getl (by omega), ?_, ?_⟩
        · simp only [h, decide_true, ↓reduceIte]
          exact e61
        · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact h2
        · simp only [h, decide_true, ↓reduceIte]
          exact h1
      · obtain ⟨h1, h2, h3⟩ := m2 h
        refine ⟨cur.length / 2 + b, by omega, ?_, by rw [h3]; exact hM'.getr (by omega), ?_, ?_⟩
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact e60
        · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
          exact h2
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact h1
    obtain ⟨t, ht, e71, hx, hb1, ha1⟩ := mid
    have hQ : PBp m0 xs A cur B l r (gOf σBp E) s.data := by
      refine ⟨hM', hPm, ⟨t, ht, e71⟩, by rw [e71]; exact hx, e64, fun E' hE' => ⟨?_, ?_⟩⟩
      · rw [ev_add64]
        have h69 : (shl5w (.var 69)).eval E' = (shl5w (bitS (.not ltL))).eval E :=
          congrArg (fun y => BinOp.apply .shl .W32 y (BitVec.ofNat 64 5)) (congrFun hE' 69)
        have h60 : (Sym.var 60).eval E' = g 60 := congrFun hE' 60
        rw [h69, oBit, h60, ev_not]
        show _ = (add64 (.lit 32) (.var 63)).eval E
        rw [u63]
        exact add_c e60 (by omega)
      · rw [ev_add64]
        have h70 : (shl5w (.var 70)).eval E' = (shl5w (bitS ltL)).eval E :=
          congrArg (fun y => BinOp.apply .shl .W32 y (BitVec.ofNat 64 5)) (congrFun hE' 70)
        have h61 : (Sym.var 61).eval E' = g 61 := congrFun hE' 61
        rw [h70, oBit, h61]
        show _ = (add64 (.lit 32) (.var 62)).eval E
        rw [u62]
        exact add_c e61 (by omega)
    refine ⟨_, leafW hb hS hA frameCut_bo frameCut_bp rfl rfl (List.mem_singleton_self _)
      (ws := [⟨true, 32 * t, 32⟩, ⟨false, 32 * (A.length + cur.length / 2), 32⟩]) rfl hm hpc okBoBp ?_ (fun w hw => ?_)
      (List.pairwise_pair.mpr (.inl Bool.false_ne_true.symm)) (fun p hp => ?_) hQ⟩
    · show [(g 17, 152), (g 18, 8), (gOf σBp E 71, 32), (g 64, 32)] = _
      rw [e17, e18, e71, e64]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨Nat.succ_pos _, by show 32 * t + 32 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
      · exact ⟨Nat.succ_pos _, by show 32 * (A.length + cur.length / 2) + 32 ≤ 32 * xs.length; omega⟩
    · have hal : bp.aliases = [(.var 64, 3, 0)] := rfl
      rw [hal] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact al0 (j := 64) (n := 32) rfl rfl

/-- **From `bp`**: the middle entry written, the fronts at the backs: the return. -/
theorem bp_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) bp (Pq rt σ S m0 bp (PBp m0 xs A cur B l r)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (XQ xs m0)) g' st') st := by
  obtain ⟨-, -, -, -, -, hM, hP, -, hx, e64, hmeet⟩ := hA.p
  have e18 := got18 hA rfl rfl
  have hlen := hM.len
  have hn2 := hM.n2
  set E := bp.envAt k g st.data with hE
  obtain ⟨m1, m2⟩ := hmeet E rfl
  have r2 : E.regions[2]? = some (g 71, 32) := rfl
  have r3 : E.regions[3]? = some (g 64, 32) := rfl
  have t1 : (SBool.cmp .eq .W64 (add64 (shl5w (.var 69)) (.var 60)) (.var 63)).eval E = true := by
    show CmpOp.apply .eq .W64 ((add64 (shl5w (.var 69)) (.var 60)).eval E) (g 63) = true
    rw [m1]
    exact eq_self _
  have t2 : (SBool.cmp .eq .W64 (add64 (shl5w (.var 70)) (.var 61)) (.var 62)).eval E = true := by
    show CmpOp.apply .eq .W64 ((add64 (shl5w (.var 70)) (.var 61)).eval E) (g 62) = true
    rw [m2]
    exact eq_self _
  have dead1 : (SBool.not (.cmp .eq .W64 (add64 (shl5w (.var 70)) (.var 61)) (.var 62))).eval E = true → False :=
    fun h => by
      rw [ev_not, t2] at h
      exact absurd h (by decide)
  refine At2.walk hp hA (cuts := cutsS) (jt := jumpTable code) wBp ⟨trivial, rfl, rfl, trivial, trivial⟩
    ⟨fun s ⟨_, hcd, _⟩ => (dead1 hcd.2.1).elim, fun s ⟨_, hcd, _⟩ => (dead1 hcd.2.1).elim, fun s ⟨_, hcd, _⟩ => ?_,
      fun s ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h1 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8
        (BinOp.apply .merge .W8 ((shl5w (.var 69)).eval E) (if (!((SBool.cmp .eq .W64
          (add64 (shl5w (.var 69)) (.var 60)) (.var 63)).eval E)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 ((shl5w (.var 69)).eval E) (if (!((SBool.cmp .eq .W64
          (add64 (shl5w (.var 69)) (.var 60)) (.var 63)).eval E)) = true then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0)))
        (BitVec.ofNat 64 0))) = true := hcd.1
    rw [t1, tst8] at h1
    exact absurd h1 (by decide)
  · have hk := leaf_same hb hS hA frameCut_bp hm wBp_put.2.2.2 (32 * (A.length + cur.length / 2))
      (32 * (A.length + cur.length / 2) + 32) 0 0 0 0 fun w hw => by
        obtain rfl := List.mem_singleton.mp hw
        exact lim_v (o := 32 * (A.length + cur.length / 2)) (sz := 32) (by show some (g 64, 32) = _; rw [e64])
          (by omega) (by omega)
    have hput0 := ent_put hm r3 (by omega) wBp_put.2.2.1 (lds_eval r2 (at0 hx)) (entW hx)
    rw [add_c' (b := 32 * (A.length + cur.length / 2)) e64 (by omega)] at hput0
    have hP' : Put m0 A cur l r (cur.length / 2 + 1) (cur.length / 2 + 1) s.data.dmem :=
      hP.add hM hk hput0 fun t _ h => by omega
    exact ⟨_, leaf0 hb hS hA frameCut_bp frameCut_x rfl rfl rfl rfl rfl (List.mem_singleton_self _) hm hpc
      okBpX2 rfl rfl e18 ((hM.keep (by omega) hk).done hP' (Nat.le_refl _))⟩

/-- **The merge**: from `bm` to the return's cut. -/
theorem bm_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) bm (Pq rt σ S m0 bm (PBm m0 xs A cur B)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (XQ xs m0)) g' st') st := by
  refine Eventually.bind (bm_step hp hb hS hA) fun _ ⟨_, _, _, h⟩ => ?_
  refine Eventually.bind (bi_run hp hb hS _ 0 rfl h) fun _ ⟨_, h⟩ => ?_
  refine Eventually.bind (bo_step hp hb hS h) fun _ h => ?_
  rcases h with h | ⟨_, h⟩
  · exact .done _ h
  · exact bp_step hp hb hS h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
