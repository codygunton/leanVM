module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeCp
public import Elf.X64.Sym.ReplaceLow

/-!
# `drift::sort`'s physical merge: the loops' state

After the shorter run's copy into the scratch the merge writes one entry per step. Its state, from
either end, is a gap in the slice (`Gap`): the slice holds `W ++ A ++ G ++ B ++ N ++ R`, the scratch
holds `V` from its entry `o`, as many entries as the gap `G`, and `W ++ A ++ V ++ B ++ N ++ R` is a
permutation of `xs`.
- From the end (`md`, `PMd`): `A` is the left run's rest, `V` the right one's, `B` the output.
- From the start (`mu`, `PMu`): `A` is the output, `V` the left run's rest, `B` the right one's.

A step writes one entry of the slice (`gap_write`). The last `memcpy` fills the gap from the scratch
(`to_mf`); the merge is then done (`mf_step`). The entries stay a permutation, whatever the keys.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv RegsOk BornApart RegionOk)

set_option Elab.async false

@[expose] public section

/-! ## Entries -/

/-- One entry, as a list. -/
theorem elems_one {d : DataMem} {a : BitVec 64} {z : Ent} (h : EntAt d a z) : ElemsAt EntAt 32 d a [z] :=
  fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    have e : off a (32 * 0) = a := by simp [off]
    rw [e]
    exact h

/-- The entry after `P`. -/
theorem elems_mid {d : DataMem} {v : BitVec 64} {P Q : List Ent} {x : Ent}
    (h : ElemsAt EntAt 32 d v (P ++ [x] ++ Q)) : EntAt d (v + BitVec.ofNat 64 (32 * P.length)) x := by
  have h1 : EntAt d (off (off v (32 * P.length)) (32 * 0)) x :=
    (Kit.elems_split (Kit.elems_split h).1).2 0 (by simp)
  have e : off (off v (32 * P.length)) (32 * 0) = v + BitVec.ofNat 64 (32 * P.length) := by simp [off]
  rw [e] at h1
  exact h1

/-- **Entries replaced in place**: the window after `P` holds `M'`, as long as `M`; the bytes outside
it are kept. -/
theorem elems_splice {d d' : DataMem} {v : BitVec 64} {P M M' Q : List Ent}
    (h : ElemsAt EntAt 32 d v (P ++ M ++ Q))
    (hM : ElemsAt EntAt 32 d' (v + BitVec.ofNat 64 (32 * P.length)) M') (hl : M'.length = M.length)
    (hk : ∀ j < 32 * (P.length + M.length + Q.length), (j < 32 * P.length ∨ 32 * (P.length + M.length) ≤ j) →
      d'.get? (v + BitVec.ofNat 64 j) = d.get? (v + BitVec.ofNat 64 j)) :
    ElemsAt EntAt 32 d' v (P ++ M' ++ Q) := by
  obtain ⟨hPM, hQ⟩ := Kit.elems_split h
  obtain ⟨hP, -⟩ := Kit.elems_split hPM
  have hP' : ElemsAt EntAt 32 d' v P := ElemsAt.of_eq entAt_local hP fun j hj => hk j (by omega) (.inl hj)
  have hQ' : ElemsAt EntAt 32 d' (off v (32 * (P ++ M').length)) Q := by
    have hQ0 : ElemsAt EntAt 32 d (off v (32 * (P ++ M').length)) Q := by
      rwa [List.length_append, hl, ← List.length_append]
    refine ElemsAt.of_eq entAt_local hQ0 fun j hj => ?_
    simp only [off, addr_add, List.length_append, hl]
    exact hk _ (by omega) (.inr (by omega))
  exact Kit.elems_append (Kit.elems_append hP' (by rwa [off])) hQ'

theorem perm_swap3 (U V Q : List Ent) : (U ++ (V ++ Q)).Perm (V ++ (U ++ Q)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right Q

theorem outFrom_spec {r : Nat} {Sy : SState} (h : OutFrom r Sy = true) :
    ∀ o ∈ [0, 8, 16, 24], ∀ t < 8, findWrite 4 (o + t) Sy.mem = some (.load r o 8, t) := fun o ho t ht =>
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h o ho) t (List.mem_range.mpr ht))

/-! ## Addresses -/

theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

/-- `p + i` equals `p + j` only for `i = j`. -/
theorem addr_eq (p : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    CmpOp.apply .eq .W64 (p + BitVec.ofNat 64 i) (p + BitVec.ofNat 64 j) = decide (i = j) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have h' : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
      have := congrArg (· - p) h
      simpa [BitVec.add_comm p, BitVec.add_sub_cancel] using this
    have := congrArg BitVec.toNat h'
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · rintro rfl
    rfl

/-- `(p + i) - (p + m)` is `t` when `i = m + t`. -/
theorem sub_addr (p : BitVec 64) {i m t : Nat} (h : i = m + t) :
    BinOp.apply .sub .W64 (p + BitVec.ofNat 64 i) (p + BitVec.ofNat 64 m) = BitVec.ofNat 64 t := by
  subst h
  have e : p + BitVec.ofNat 64 (m + t) = BitVec.ofNat 64 t + (p + BitVec.ofNat 64 m) := by
    rw [BitVec.add_comm (BitVec.ofNat 64 t), BitVec.add_assoc, BitVec.ofNat_add]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, BitVec.add_sub_cancel]

/-- An address by an equal offset. -/
theorem addr_congr {x p : BitVec 64} {i j : Nat} (h : x = p + BitVec.ofNat 64 i) (e : i = j) :
    x = p + BitVec.ofNat 64 j := by
  subst e; exact h

/-- The low byte of a byte merged in. -/
theorem trunc8_merge (x y : BitVec 64) :
    UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x y) = UnOp.apply .trunc .W8 y := by
  show ext .W8 (low .W8 (x.replaceLow (low .W8 y))) = ext .W8 (low .W8 y)
  exact congrArg (ext .W8) (setWidth_replaceLow x (low .W8 y))

section
variable [Kraken.Labels] {E : Env} {x y : Sym} {c : SBool} {p : BitVec 64} {m m' t : Nat}

/-- A step's advance when its test holds: one entry. -/
theorem step32_one (hc : c.eval E = true) : (step32 x c).eval E = BitVec.ofNat 64 (32 * 1) := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8
    (BinOp.apply .merge .W8 (x.eval E) (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
    (BitVec.ofNat 64 5) = _
  rw [hc, trunc8_merge]
  decide

/-- A step's advance when its test fails: none. -/
theorem step32_zero (hc : c.eval E = false) : (step32 x c).eval E = BitVec.ofNat 64 (32 * 0) := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8
    (BinOp.apply .merge .W8 (x.eval E) (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
    (BitVec.ofNat 64 5) = _
  rw [hc, trunc8_merge]
  decide

/-- A pointer advanced by `t` entries. -/
theorem ptr_inc (hs : x.eval E = BitVec.ofNat 64 (32 * t)) (hy : y.eval E = p + BitVec.ofNat 64 (32 * m))
    (h : m + t = m') : (add64 x y).eval E = p + BitVec.ofNat 64 (32 * m') := by
  show BinOp.apply .add .W64 (x.eval E) (y.eval E) = _
  rw [hs, hy]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact addr_c (by omega)

/-- A pointer one entry back. -/
theorem ptr_dec (hy : y.eval E = p + BitVec.ofNat 64 (32 * m)) (h : m = m' + 1) :
    (add64 m32 y).eval E = p + BitVec.ofNat 64 (32 * m') := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (y.eval E) = _
  rw [hy]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact addr_m32 (by omega)

/-- A pointer one entry back, the constant on the right. -/
theorem ptr_dec' (hy : y.eval E = p + BitVec.ofNat 64 (32 * m)) (h : m = m' + 1) :
    (add64 y m32).eval E = p + BitVec.ofNat 64 (32 * m') := by
  show BinOp.apply .add .W64 (y.eval E) (BitVec.ofNat 64 18446744073709551584) = _
  rw [hy]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact (BitVec.add_comm _ _).trans (addr_m32 (by omega))

theorem not_true_of (h : c.eval E = false) : (SBool.not c).eval E = true := congrArg Bool.not h

theorem not_false_of (h : c.eval E = true) : (SBool.not c).eval E = false := congrArg Bool.not h

end

/-! ## The state -/

/-- **A merge under way**: the slice holds `W ++ A ++ G ++ B ++ N ++ R`, the scratch holds `V` from its
entry `o`, as many entries as the gap `G`; with `V` in the gap a permutation of `xs`. `W` is the runs
`rs` below the merged two, the next run `N`. -/
structure Gap (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem)
    (W A G V B N R : List Ent) (rs ds : List Nat) (o : Nat) : Prop where
  mg : MgOk m0 g
  depth : (g 49).toNat ≤ 64
  slice : ElemsAt EntAt 32 d (reg m0 .rdi) (W ++ A ++ G ++ B ++ N ++ R)
  gap : G.length = V.length
  scr : ElemsAt EntAt 32 d (reg m0 .rdx + BitVec.ofNat 64 (32 * o)) V
  fit : o + V.length ≤ (reg m0 .rcx).toNat
  short : o + V.length ≤ xs.length
  perm : (W ++ A ++ V ++ B ++ N ++ R).Perm xs
  runs : RunsAt (reg m0 .rcx).toNat eager rs W
  bottom : rs.head? = some 1
  stack : StackAt d (rspOf m0 - BitVec.ofNat 64 F) rs ds
  depths : DepthsOk ds
  next : RunOk (reg m0 .rcx).toNat eager (g 33).toNat N
  last : N = [] → R = []
  last0 : N = [] → (g 49).toNat = 0
  scan : (g 23).toNat = W.length + A.length + V.length + B.length
  top : (g 50).toNat = rs.length
  sum : (g 54).toNat = A.length + V.length + B.length

/-- A merge's state reads six ghosts. -/
theorem Gap.ghost {m0 : MachineData} {xs : List Ent} {eager : Bool} {g g' : Nat → BitVec 64} {d : DataMem}
    {W A G V B N R : List Ent} {rs ds : List Nat} {o : Nat} (h : Gap m0 xs eager g d W A G V B N R rs ds o)
    (e23 : g' 23 = g 23) (e27 : g' 27 = g 27) (e33 : g' 33 = g 33) (e49 : g' 49 = g 49)
    (e50 : g' 50 = g 50) (e54 : g' 54 = g 54) : Gap m0 xs eager g' d W A G V B N R rs ds o :=
  { h with
    mg := by unfold MgOk; rw [e27]; exact h.mg
    depth := by rw [e49]; exact h.depth
    next := by rw [e33]; exact h.next
    last0 := by rw [e49]; exact h.last0
    scan := by rw [e23]; exact h.scan
    top := by rw [e50]; exact h.top
    sum := by rw [e54]; exact h.sum }

/-- **The facts at `md`**, the merge from the end, `n` entries left in the runs: the left run's rest
`A` and the scratch's `V` not empty; the left run's start (ghost 55) and rest's end (60), its last entry
(62); the scratch's rest's end (59), its last entry (61); the output (58), the gap's last entry. -/
def PMd (m0 : MachineData) (xs : List Ent) (eager : Bool) (n : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ W A G V B N R rs ds, Gap m0 xs eager g d.dmem W A G V B N R rs ds 0 ∧ A.length + V.length = n ∧
    0 < A.length ∧ 0 < V.length ∧ g 55 = reg m0 .rdi + BitVec.ofNat 64 (32 * W.length) ∧
    g 60 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)) ∧
    g 62 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + (A.length - 1))) ∧
    g 59 = reg m0 .rdx + BitVec.ofNat 64 (32 * V.length) ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (32 * (V.length - 1)) ∧
    g 58 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + (V.length - 1)))

/-- **The facts at `mu`**, the merge from the start, `n` entries left in the runs: the scratch's rest
`V` and the right run's `B` not empty; the right run's rest (ghost 63), the scratch's (64) and its end
(66), the output (65), the gap's first entry. -/
def PMu (m0 : MachineData) (xs : List Ent) (eager : Bool) (n : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ W A G V B N R rs ds o, Gap m0 xs eager g d.dmem W A G V B N R rs ds o ∧ V.length + B.length = n ∧
    0 < V.length ∧ 0 < B.length ∧
    g 63 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length + V.length)) ∧
    g 64 = reg m0 .rdx + BitVec.ofNat 64 (32 * o) ∧
    g 66 = reg m0 .rdx + BitVec.ofNat 64 (32 * (o + V.length)) ∧
    g 65 = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length))

/-- **The facts at `mf`**: the merge done. -/
def PMf (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ DoneM m0 xs eager g d.dmem

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-! ## The windows -/

/-- An entry of the scratch and one of the slice, apart. -/
theorem sv_apart (hb : Base rt S σ xs [] m0) {o i : Nat} (ho : o + 32 ≤ 32 * (reg m0 .rcx).toNat)
    (hi : i + 32 ≤ 32 * xs.length) :
    Apart (reg m0 .rdx + BitVec.ofNat 64 o) 32 (reg m0 .rdi + BitVec.ofNat 64 i) 32 := by
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  have hap : Apart (reg m0 .rdi) (32 * xs.length) (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  unfold NoWrap at hnws
  unfold Apart at hap ⊢
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two entries of the slice, apart. -/
theorem vv_apart (hb : Base rt S σ xs [] m0) {i j : Nat} (hij : i + 32 ≤ j ∨ j + 32 ≤ i)
    (hi : i + 32 ≤ 32 * xs.length) (hj : j + 32 ≤ 32 * xs.length) :
    Apart (reg m0 .rdi + BitVec.ofNat 64 i) 32 (reg m0 .rdi + BitVec.ofNat 64 j) 32 := by
  have hend := hb.v_end
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A leaf into a cut with three windows** (regions 2 to 4, ghosts `j2` to `j4`), entries of the slice
or the scratch, pairwise apart. -/
theorem leaf3 (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A B : Cut2}
    {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A)
    (hcB : FrameCut B) {j2 j3 j4 : Nat} (hrs : B.rs = rs0 ++ [(j2, 32), (j3, 32), (j4, 32)])
    (hro : B.ro = [1]) (hbn : B.born = [2, 3, 4]) (hbd : B.bounds = []) (hdB : (0, 0, F) ∈ B.dirty)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {p : Nat} (hok : edgeOkF 18 σ' A B p Sy (writable A) = true)
    (e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 F)
    (e18 : gOf σ' (A.envAt k g st.data) 18 = gotAddr "memcpy")
    (h2 : RegionOk F σ S m0 B 2 (gOf σ' (A.envAt k g st.data) j2) 32)
    (h3 : RegionOk F σ S m0 B 3 (gOf σ' (A.envAt k g st.data) j3) 32)
    (h4 : RegionOk F σ S m0 B 4 (gOf σ' (A.envAt k g st.data) j4) 32)
    (a23 : Apart (gOf σ' (A.envAt k g st.data) j2) 32 (gOf σ' (A.envAt k g st.data) j3) 32)
    (a24 : Apart (gOf σ' (A.envAt k g st.data) j2) 32 (gOf σ' (A.envAt k g st.data) j4) 32)
    (a34 : Apart (gOf σ' (A.envAt k g st.data) j3) 32 (gOf σ' (A.envAt k g st.data) j4) 32)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ : Q' (gOf σ' (A.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') (gOf σ' (A.envAt k g st.data)) s := by
  set g' := gOf σ' (A.envAt k g st.data)
  have reg2 : (B.regions g')[2]? = some (g' j2, 32) := by rw [Cut.regions_get, hrs]; rfl
  have reg3 : (B.regions g')[3]? = some (g' j3, 32) := by rw [Cut.regions_get, hrs]; rfl
  have reg4 : (B.regions g')[4]? = some (g' j4, 32) := by rw [Cut.regions_get, hrs]; rfl
  have hreg : RegsOk F σ S m0 B g' := fun r b n hbr => by
    rw [Cut.regions_get, hrs] at hbr
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17]; exact Kit.frame_regionOk (by rw [hro]; decide) (by rw [hbn]; decide)
    | 1, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e18]; exact Kit.got_ok hb (by rw [hro]; decide) (by rw [hbn]; decide)
    | 2, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact h2
    | 3, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact h3
    | 4, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      exact h4
    | r + 5, hbr => cases hbr
  have key : ∀ r b n, r ∈ B.born → (B.regions g')[r]? = some (b, n) →
      (r = 2 ∧ b = g' j2 ∧ n = 32) ∨ (r = 3 ∧ b = g' j3 ∧ n = 32) ∨ (r = 4 ∧ b = g' j4 ∧ n = 32) := by
    intro r b n hr h
    rw [hbn] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [reg2] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .inl ⟨rfl, rfl, rfl⟩
    · rw [reg3] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    · rw [reg4] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h).symm
      exact .inr (.inr ⟨rfl, rfl, rfl⟩)
  have hba : BornApart B g' := fun r r' b b' n n' hne hr hr' hbr hbr' => by
    rcases key r b n hr hbr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases key r' b' n' hr' hbr' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact absurd rfl hne
    · exact a23
    · exact a24
    · exact apart_symm a23
    · exact absurd rfl hne
    · exact a34
    · exact apart_symm a24
    · exact apart_symm a34
    · exact absurd rfl hne
  exact Kit.next_at hb hS hA hcA hcB hdB hm hpc hok hreg hba hal (fun q hq => by rw [hbd] at hq; cases hq) hQ

/-! ## A step's memory -/

/-- **A leaf that writes the frame and the output entry** (region 4, at `g j4`): every other byte of the
slice and the scratch kept. -/
theorem vs_kept (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A P g st) (hcA : FrameCut A) {j4 : Nat}
    (h4 : A.rs[4]? = some (j4, 32)) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy limO = true) {a : BitVec 64} (ha : Kit.VS m0 a) (hout : ¬InRange (g j4) 32 a) :
    s.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hbq, h1, h2⟩ => ?_
  simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (Kit.VS.ok (F := F) hb ha).2.1
      (Kit.dirty_frame hA hcA ⟨_, List.mem_singleton_self _, b, sz, hbq, h1, h2⟩ |>.ok hb hS).1
  · have hnw := hA.wf.noWrap 4 b sz hbq
    have hbq' : (A.regions g)[4]? = some (b, sz) := hbq
    rw [Cut.regions_get, h4] at hbq'
    have e : (b, sz) = (g j4, 32) := (Option.some.inj hbq').symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only at h1 h2
    exact hout (by rw [inRange_iff hnw]; omega)

/-- **One entry of the slice written**: the one after `P`, now `z`; the scratch and the run stack kept. -/
theorem gap_write (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {C : Cut2}
    {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C P' g st) (hcA : FrameCut C) {j4 : Nat}
    (h4 : C.rs[4]? = some (j4, 32)) (hm : Match (C.envAt k g st.data) Sy s.data)
    (hw : writesWithin Sy limO = true) (hs : StackKept Sy = true)
    (hr0 : (C.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    {W A G V B N R : List Ent} {rs ds : List Nat} {o : Nat}
    (h : Gap m0 xs eager g st.data.dmem W A G V B N R rs ds o) {P Q : List Ent} {w z : Ent}
    (hold : W ++ A ++ G ++ B ++ N ++ R = P ++ [w] ++ Q)
    (hj : g j4 = reg m0 .rdi + BitVec.ofNat 64 (32 * P.length)) (hz : EntAt s.data.dmem (g j4) z) :
    ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (P ++ [z] ++ Q) ∧
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (32 * o)) V ∧
      StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 F) rs ds := by
  have hlen := h.perm.length_eq
  have hl := congrArg List.length hold
  simp only [List.length_append, List.length_singleton] at hlen hl
  have hg := h.gap
  have hfit := h.fit
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  have hap : Apart (reg m0 .rdi) (32 * xs.length) (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  unfold NoWrap at hnws
  unfold Apart at hap
  refine ⟨?_, ElemsAt.of_eq entAt_local h.scr fun i hi => ?_, stackAt_leaf hm hr0 hs h.stack h.depths⟩
  · have hv := h.slice
    rw [hold] at hv
    refine elems_splice hv (elems_one (by rw [← hj]; exact hz)) rfl fun j hj1 hj2 => ?_
    rw [List.length_singleton] at hj1 hj2
    refine vs_kept hb hS hA hcA h4 hm hw (.inl ?_) fun hin => ?_
    · rw [inRange_iff (by rw [hb.2.2.1]; omega), toNat_add_ofNat _ _ (by omega), hb.2.2.1]
      omega
    · rw [hj, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hin
      omega
  · rw [addr_add]
    refine vs_kept hb hS hA hcA h4 hm hw (.inr ?_) fun hin => ?_
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hj, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hin
      omega

/-! ## The last copy -/

/-- **The merge's last `memcpy`**, from a loop's cut: the scratch's rest `V` fills the gap; the merge is
done at `mf`. -/
theorem to_mf (hb : Base rt S σ xs [] m0) (hS : F ≤ S) (hcpy : MemcpySpec rt (S - F)) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {Sy : SState} (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    {j2 j3 j4 : Nat} (hrs : C.rs = rs0 ++ [(j2, 32), (j3, 32), (j4, 32)]) (hbn : C.born = [2, 3, 4])
    (hm : Match (C.envAt k g st.data) Sy s.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hpc : Stop.Ok (C.envAt k g st.data) k s (.call "memcpy" 243))
    (hok : callOk2 [] [] [] C mf 2 Sy (writable C) clim3 [] = true) (e18 : g 18 = gotAddr "memcpy")
    {W A G V B N R : List Ent} {rs ds : List Nat} {o : Nat}
    (h : Gap m0 xs eager g s.data.dmem W A G V B N R rs ds o)
    (hrdi : reg s.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)))
    (hrsi : reg s.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (32 * o))
    (hrdx : reg s.data .rdx = BitVec.ofNat 64 (32 * V.length)) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g' st2 ∧ KeepM g g') s := by
  obtain ⟨-, -, -, hregA, -, -⟩ := hA.p
  have hlen := h.perm.length_eq
  simp only [List.length_append] at hlen
  have hg := h.gap
  have hfit := h.fit
  have hend := hb.v_end
  have hnws := hb.s_region.1.1
  have hap : Apart (reg m0 .rdi) (32 * xs.length) (reg m0 .rdx) (32 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hb.regions.2 (List.mem_cons_self ..)
  unfold NoWrap at hnws
  have e17 := Kit.base17 hA
  have hdst : (reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length))).toNat =
      (reg m0 .rdi).toNat + 32 * (W.length + A.length) := toNat_add_ofNat _ _ (by omega)
  have hWin : Kit.Within (reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length)), 32 * V.length)
      (reg m0 .rdi, 32 * xs.length) := by
    unfold Kit.Within; simp only; rw [hdst]; omega
  have hsrc : V = [] ∨ Kit.InVS m0 xs (reg m0 .rdx + BitVec.ofNat 64 (32 * o), 32 * V.length) := by
    rcases Nat.eq_zero_or_pos V.length with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    · refine .inr (.inr ?_)
      unfold Kit.Within; simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hst' : Apart (reg m0 .rdi + BitVec.ofNat 64 (32 * (W.length + A.length))) (32 * V.length)
      (reg m0 .rdx + BitVec.ofNat 64 (32 * o)) (32 * V.length) := by
    unfold Apart at hap ⊢
    rcases Nat.eq_zero_or_pos V.length with h0 | h0
    · omega
    · rw [hdst, toNat_add_ofNat _ _ (by omega)]; omega
  have hcl : ∀ r b n, (C.regions g)[r]? = some (b, n) → r ∈ C.born → ∀ i < n,
      InLim (C.envAt k g st.data) clim3 (b + BitVec.ofNat 64 i) := by
    intro r b n hbr hr i hi
    have hnw := hA.wf.noWrap r b n hbr
    have hq : (r, 0, n) ∈ clim3 := by
      have hbr' := hbr
      rw [Cut.regions_get, hrs] at hbr'
      rw [hbn] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · obtain rfl : 32 = n := (Prod.mk.inj (Option.some.inj hbr')).2
        decide
      · obtain rfl : 32 = n := (Prod.mk.inj (Option.some.inj hbr')).2
        decide
      · obtain rfl : 32 = n := (Prod.mk.inj (Option.some.inj hbr')).2
        decide
    exact ⟨(r, 0, n), hq, b, n, hbr, by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hclv : ∀ a, InLim (C.envAt k g st.data) clim3 a → Kit.VS m0 a := by
    intro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    have key : q.1 ∈ C.born ∧ q.2.1 = 0 ∧ q.2.2 = sz := by
      have hbq' : (C.regions g)[q.1]? = some (b, sz) := hbq
      rw [Cut.regions_get, hrs] at hbq'
      rw [hbn]
      simp only [clim3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · obtain rfl : 32 = sz := (Prod.mk.inj (Option.some.inj hbq')).2
        decide
      · obtain rfl : 32 = sz := (Prod.mk.inj (Option.some.inj hbq')).2
        decide
      · obtain rfl : 32 = sz := (Prod.mk.inj (Option.some.inj hbq')).2
        decide
    obtain ⟨hr, h0, hsz⟩ := key
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact hregA.bornVS q.1 hr b sz hbq i hi
  refine Eventually.mono (Kit.memcpy_at (Stp := fun _ => False)
    (Q' := fun g' d => PMf m0 xs eager g' d ∧ KeepM g g') hb hS (by decide) hcpy hA hcA frameCut_mf (by decide) rfl hm hrsp hpc
    rfl hok hcl hclv hsrc (.inl hWin) hst' hrdi hrsi hrdx h.scr
    (rs0_regsOk hb (B := mf) (g := gOf [] (C.envAt k g st.data)) rfl rfl rfl e17 e18).1
    (rs0_regsOk hb (B := mf) (g := gOf [] (C.envAt k g st.data)) rfl rfl rfl e17 e18).2
    (fun _ _ q hq => by cases hq) fun d2 hV2 hvs hfr _ => ?_)
    fun _ h => h.elim (fun ⟨g', h⟩ => ⟨g', at2_and h⟩) False.elim
  have hv := h.slice
  have e : W ++ A ++ G ++ B ++ N ++ R = (W ++ A) ++ G ++ (B ++ N ++ R) := by simp only [List.append_assoc]
  rw [e] at hv
  have hv2 := elems_splice (d' := d2.dmem) (M' := V) hv (by rw [List.length_append]; exact hV2) hg.symm
    fun j hj1 hj2 => by
      simp only [List.length_append] at hj1 hj2
      refine hvs _ (.inl ?_) fun hin => ?_
      · rw [inRange_iff (by rw [hb.2.2.1]; omega), toNat_add_ofNat _ _ (by omega), hb.2.2.1]
        omega
      · rw [inRange_iff (by rw [hdst]; omega), hdst, toNat_add_ofNat _ _ (by omega)] at hin
        omega
  refine ⟨⟨h.mg, h.depth, W, A ++ V ++ B, N, R, rs, ds, by simpa only [List.append_assoc] using hv2,
    by simpa only [List.append_assoc] using h.perm, h.runs, h.bottom,
    stackAt_frame hb hS h.stack h.depths hfr, h.depths, h.next, h.last, h.last0, ?_, h.top, ?_⟩, rfl, rfl⟩
  · exact h.scan.trans (by simp only [List.length_append]; omega)
  · exact h.sum.trans (by simp only [List.length_append])

/-- **From `mf`**: the merge done, to the push or the merge loop's head. -/
theorem mf_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mf (Pq rt σ S m0 mf (PMf m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  obtain ⟨-, -, -, -, -, hmg, h49, hD⟩ := hA.p
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := mf) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (mf.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← Kit.base17 hA]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, s0, s1⟩ := wMerge_stack
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMf ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (done_ps hpre hS hA frameCut_mf rfl hr0 e18 hmg h49 hD hm hpc okMfPs s0
        (of_decide_eq_true (le1_eq (x := g 50) hc.1).symm))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (done_mh hpre hS hA frameCut_mf rfl hr0 e18 hmg h49 hD hm hpc okMfMh s1
        (Nat.lt_of_not_le (of_decide_eq_false (le1_eq (x := g 50) hc.1).symm)))), trivial⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
