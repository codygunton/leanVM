module

public import ProverAsm.Runtime.X64.Topology.HashSet.Masks
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashEnd
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks

/-!
# `reserve_rehash`: the loop over the full buckets

`Lp` is the loop's state at the group `G` of the old table, its buckets from `n` on still to move; `Cur` the state while
bucket `i` is moved. `at133` and `at137` find the group with the next full bucket, `at144` the bucket, `at147` hashes
its string. `at155` and `at200` probe the new table for a group with a bucket that is not full, `at163` to `at209` find
that bucket, and `at170` writes it.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Shim.Drop.Hints (nlo mergeXor_lo xorZero andZero clr_lo)
open ProverX64V3Clmul.Std.MakeHasherClosure0 (code jumpTargets)

@[expose] public section

/-- The frame's spilled words in the loop. -/
def exD (ctrl : BitVec 64) (t : SetTab) (m0 : MachineData) (b : Nat) : List (Nat × BitVec 64) :=
  [(72, ctrl), (24, reg m0 .rdi), (64, BitVec.ofNat 64 (capOf (b - 1))), (40, BitVec.ofNat 64 (b - 1)),
    (16, BitVec.ofNat 64 t.mask), (32, BitVec.ofNat 64 t.items)]

/-- **The loop's state** in the old table's group `G`: the new table `u` holds the strings `l`, and the full buckets
from `n` on are left. -/
structure Lp [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (σ : RtState) (nb : BitVec 64) (b G n : Nat) (u : SetTab) (l : List Str) (m : MachineData) :
    Prop where
  mid : Mid rt S σ0 R ctrl t m0 σ nb b (exD ctrl t m0 b) 8 u l m
  room : Room t nb b
  hG : 16 * G ≤ t.mask
  left : rest t n ≠ []
  all : (l ++ (rest t n).map t.key).Perm (setStrs t)
  r12 : reg m .r12 = nb + BitVec.ofNat 64 (24 * b)
  rbx : reg m .rbx = BitVec.ofNat 64 (16 * G)
  rbp : reg m .rbp = ctrl + BitVec.ofNat 64 (16 * G)
  r15 : reg m .r15 = BitVec.ofNat 64 (rest t n).length
  rdi : reg m .rdi = ctrl

/-- **The state while bucket `i` is moved.** -/
structure Cur [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (σ : RtState) (nb : BitVec 64) (b G i : Nat) (u : SetTab) (l : List Str) (m : MachineData) :
    Prop where
  mid : Mid rt S σ0 R ctrl t m0 σ nb b (exD ctrl t m0 b) 8 u l m
  room : Room t nb b
  hG : 16 * G ≤ t.mask
  hi : i ≤ t.mask
  hf : t.Full i
  hGi : 16 * G ≤ i
  all : (l ++ t.key i :: (rest t (i + 1)).map t.key).Perm (setStrs t)
  r12 : reg m .r12 = nb + BitVec.ofNat 64 (24 * b)
  r13 : reg m .r13 = BitVec.ofNat 64 i
  rbx : reg m .rbx = BitVec.ofNat 64 (16 * G)
  rbp : reg m .rbp = ctrl + BitVec.ofNat 64 (16 * G)
  r14 : (∃ c, Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg m .r14)) ∧ (reg m .r14).toNat % 2 ^ 16 ≠ 0 ∧
    16 * G + (UnOp.apply .ctz .W32 (reg m .r14)).toNat = i
  r15 : reg m .r15 = BitVec.ofNat 64 ((rest t (i + 1)).length + 1)

/-- The probe's registers besides `Cur`'s: the new table's mask and the old one's. -/
def Pr (t : SetTab) (b : Nat) (m : MachineData) : Prop :=
  reg m .r8 = BitVec.ofNat 64 (b - 1) ∧ reg m .r9 = BitVec.ofNat 64 t.mask

/-- **The loop goes on or ends** after bucket `i`: what the rest of the function has to be shown for. -/
def Next [Host] (rt : Runtime) (S k : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (nb : BitVec 64) (b i : Nat) : Prop :=
  (∀ st σ G u l c, Lp rt S σ0 R ctrl t m0 σ nb b G (i + 1) u l st.data → 16 * G + c = i + 1 → c ≤ 16 →
    Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14) → st.pc = Host.addrOf (k + 133) →
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st) ∧
  ∀ st σ u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st

end

public section

/-! ## Values -/

section
variable [Kraken.Labels]

/-- An alias's fact, from the address of its region. -/
theorem al0 {env : Env} {r n : Nat} {a : BitVec 64} {x : Sym} (hb : env.regions[r]? = some (a, n))
    (hx : x.eval env = a) : x.eval env = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hb, hx]
  exact (BitVec.add_zero _).symm

/-- A region's alignment, as an aligned load checks it. -/
theorem al16_ok {env : Env} {r n : Nat} {a : BitVec 64} (hb : env.regions[r]? = some (a, n)) (ha : a.toNat % 16 = 0) :
    ((al16 r).1.eval env).toNat < (al16 r).2 := by
  show ((Sym.bin .and .W64 (.ptr r ((0 : Nat) : Int)) (.lit 15)).eval env).toNat < 1
  rw [Sym.eval, eval_ptr hb 0]
  simp only [BinOp.apply, low_W64, ext_W64, Sym.eval]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, show (BitVec.ofNat 64 0).toNat = 0 from rfl]
  have := a.isLt
  rw [Nat.add_zero, Nat.mod_eq_of_lt this]
  omega

theorem and_eval {env : Env} {x y : Sym} : (Sym.bin .and .W64 x y).eval env = x.eval env &&& y.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

omit [Kraken.Labels] in
theorem and_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 y = BitVec.ofNat 64 (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]

omit [Kraken.Labels] in
theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- One less, of a count. -/
theorem pred_ofNat (n : Nat) : BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem neg_eval {env : Env} {x : Sym} : (Sym.un .neg .W64 x).eval env = -x.eval env := by
  simp only [Sym.eval, UnOp.apply, low_W64, ext_W64]

/-- `24 i`, as the copy computes it from a register. -/
theorem x24_eval {env : Env} {r : Reg64} {i : Nat} (h : env.regs r = BitVec.ofNat 64 i) :
    (x24 r).eval env = BitVec.ofNat 64 (24 * i) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := rfl
  simp only [x24, addS, Sym.eval, BinOp.apply, low_W64, ext_W64, hs, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

/-- `-24 i`, as the loads of a string compute it. -/
theorem neg24_eval {env : Env} {i : Nat} (h : env.regs .r13 = BitVec.ofNat 64 i) :
    neg24.eval env = -BitVec.ofNat 64 (24 * i) := by
  simp only [neg24, addS, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat, Width.bits]
  omega

end

/-- The byte the code writes, `hash >> 57`: a full one. -/
theorem h2_full (x : BitVec 64) : (UInt8.ofNat (x.toNat / 2 ^ 57)).toNat < 0x80 := by
  have := x.isLt
  rw [UInt8.toNat_ofNat']
  have h : x.toNat / 2 ^ 57 < 128 := by omega
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  exact h

/-! ## The states -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {ctrl : BitVec 64} {t : SetTab}
  {m0 m m1 m2 : MachineData} {R L : List Blk} {ex : List (Nat × BitVec 64)} {d G n i : Nat} {nb : BitVec 64} {b : Nat}
  {u : SetTab} {l : List Str}

/-- A table with a full bucket is allocated. -/
theorem mask_ne (he : Ent rt S σ0 ctrl t m0) (hi : i ≤ t.mask) (hf : t.Full i) : t.mask ≠ 0 := fun h0 ↦ by
  have h1 := he.items_eq
  rw [h0, show capOf 0 = 0 from rfl, he.tab.items, count_none_length] at h1
  have h2 : t.key i ∈ setStrs t := List.mem_map.mpr ⟨i, by
    rw [← rest_zero]
    exact mem_rest.mpr ⟨hi, hf, Nat.zero_le _⟩, rfl⟩
  rw [List.length_eq_zero_iff.mp h1] at h2
  exact nomatch h2

/-- The old table is still there. -/
theorem Base.oldMem (he : Ent rt S σ0 ctrl t m0) (h : Base rt S σ0 R ctrl t m0 σ L ex d m) (h0 : t.mask ≠ 0) :
    TabMem m.dmem (oldAt ctrl t) (t.mask + 1) t := by
  have hb := he.blk h0
  refine (he.oldMem h0).agree fun o ho ↦ h.old _ (.inr ?_)
  obtain ⟨R', hR⟩ := he.ok.2.1
  have hl := he.pre.2.2.1.2.2 (tabBlk (oldAt ctrl t) (t.mask + 1)) (hR.mem_iff.mpr (List.mem_append_left _ (by
    rw [hb]
    exact List.mem_singleton_self _)))
  rw [hb]
  exact inBlks_single.mpr (inRange_at hl.2.1 ho)

theorem old_mem (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0) :
    tabBlk (oldAt ctrl t) (t.mask + 1) ∈ tabBlk nb b :: setBlk ctrl t := by
  rw [he.blk h0]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [Kraken.Labels] in
theorem ctrl_at (j : Nat) : oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + j) = ctrl + BitVec.ofNat 64 j := by
  rw [← addr_add, ← ctrl_eq]

theorem Cur.lens (he : Ent rt S σ0 ctrl t m0) (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l m) :
    l.length + (rest t (i + 1)).length + 1 = t.items := by
  have := h.all.length_eq
  rw [List.length_append, List.length_cons, List.length_map] at this
  rw [he.tab.items, count_none_length]
  omega

/-- The new table has a bucket that is not full. -/
theorem Cur.not_full (he : Ent rt S σ0 ctrl t m0) (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l m) :
    ∃ e ≤ u.mask, ¬ u.Full e := by
  have h1 := h.lens he
  have h2 := h.room.cap
  have h3 := RawTable.capOf_lt (b - 1)
  obtain ⟨e, he', hc⟩ := h.mid.fill.exists_empty (by omega)
  exact ⟨e, he', not_full_of_empty hc⟩

/-- **`Cur` through a walk or a call** that keeps the callee-saved registers. -/
theorem Cur.next (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l m)
    (hM : Mid rt S σ0 R ctrl t m0 σ' nb b (exD ctrl t m0 b) 8 u l m1)
    (hr : ∀ r, calleeSaved r = true → reg m1 r = reg m r) : Cur rt S σ0 R ctrl t m0 σ' nb b G i u l m1 :=
  { h with
    mid := hM
    r12 := (hr .r12 rfl).trans h.r12
    r13 := (hr .r13 rfl).trans h.r13
    rbx := (hr .rbx rfl).trans h.rbx
    rbp := (hr .rbp rfl).trans h.rbp
    r14 := by rw [hr .r14 rfl]; exact h.r14
    r15 := (hr .r15 rfl).trans h.r15 }

/-- **A call that has no effect on the runtime**: it writes its own stack. -/
theorem eff_of_noEffect (h : RtPre rt S' σ m1) (hp : NoEffectPost S' m1 m2) (hd : m2.df = false) :
    Eff rt S' σ σ NoG [] [] m1 m2 := by
  have h1 := h.1.1
  have h2 := h.1.2.1
  have hs : ∀ p, scratch m1 S' p → scratchRet m1 S' p := fun p hp ↦ by
    rw [scratch_iff h1] at hp
    rw [scratchRet_iff h1 h2]
    omega
  have hown : ∀ p, scratch m1 S' p → ¬ σ.own p := fun p hp ↦ h.2.2.2.1 p (hs p hp)
  exact {
    post := ⟨⟨hp.2.1, fun p _ ↦ hp.2.2 p⟩, rt.inv_frame σ _ _ h.2.1 fun p hq ↦ hp.1 p fun hw ↦ hown p hw hq,
      LiveApart.of_kept h.2.2.1 hp.2.2, fun p hq ↦ hp.1 p fun hw ↦ hq (.inr (.inl hw)), fun _ hq ↦ .inl hq,
      GotSlots.of_sameOutside h.2.2.2.2.1 hp.1 fun l hl i hi hw ↦ h.2.2.2.2.2 l hl i hi (hs _ hw), rfl, rfl⟩
    own := fun _ hq ↦ .inl hq
    live := fun _ hR ↦ ⟨[], hR⟩
    fresh := fun _ hb ↦ nomatch hb
    hole := HoleKept.of_sameOutside hp.1 fun p hw ↦ stackOk_mapped h.1 (hs p hw)
    df := hd
    new := fun _ hb ↦ .inl hb }

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab} {m0 : MachineData}
  {R : List Blk} {nb : BitVec 64} {b G n i : Nat} {u : SetTab} {l : List Str} {st : MachineState}

/-! ## The next full bucket -/

/-- **A bucket is found**: from `144`. -/
theorem at144 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Lp rt S σ0 R ctrl t m0 σ nb b G n u l st.data) {c : Nat} (hc : 16 * G + c = n)
    (hx : Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14)) (h0 : (reg st.data .r14).toNat % 2 ^ 16 ≠ 0)
    (hpc : st.pc = Host.addrOf (k + 144))
    (cont : ∀ st1 i, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → reg st1.data .rdi = ctrl →
      (rest t (i + 1)).length < (rest t n).length → st1.pc = Host.addrOf (k + 147) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  refine walkB hp he hS h.mid.base rfl (Rs := []) (fun _ h ↦ nomatch h) rfl (j := 0) (d := 8) w144 hpc
    (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh hB1 hoff ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  obtain ⟨j, hj, hj16, hjf, hcj, hlow⟩ := hx.first h0
  have hi : 16 * G + j ≤ t.mask := full_le he.tab.shape h.hG hj16 hjf
  have hrest : rest t n = (16 * G + j) :: rest t (16 * G + j + 1) :=
    rest_cons hi hjf (by omega) fun x h1 h2 ↦ by
      have := hlow (x - 16 * G) (by omega) (by omega)
      rwa [show 16 * G + (x - 16 * G) = x by omega] at this
  have e14 : reg st1.data .r14 = reg st.data .r14 := hm.regs .r14 _ rfl
  refine cont st1 (16 * G + j) ⟨h.mid.keep he hB1 hoff, h.room, h.hG, hi, hjf, Nat.le_add_right _ _, ?_,
    (hm.regs .r12 _ rfl).trans h.r12, ?_, (hm.regs .rbx _ rfl).trans h.rbx, (hm.regs .rbp _ rfl).trans h.rbp, ?_, ?_⟩
    ((hm.regs .rdi _ rfl).trans h.rdi) (by rw [hrest]; exact Nat.lt_succ_self _) hpc1
  · have := h.all
    rwa [hrest, List.map_cons] at this
  · refine (hm.regs .r13 _ rfl).trans ?_
    rw [add64]
    show reg st.data .rbx + UnOp.apply .ctz .W32 (reg st.data .r14) = _
    rw [h.rbx, ← ofNat_self (UnOp.apply .ctz .W32 (reg st.data .r14)), hj, ← BitVec.ofNat_add]
  · rw [e14]
    exact ⟨⟨c, hx⟩, h0, by rw [hj]⟩
  · refine ((hm.regs .r15 _ rfl).trans h.r15).trans ?_
    rw [hrest, List.length_cons]

/-- **The next groups**, until one has a full bucket. The buckets left start after the group `G`. -/
theorem at137 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S) : ∀ (f : Nat) {G : Nat}
    {st : MachineState}, Lp rt S σ0 R ctrl t m0 σ nb b G (16 * (G + 1)) u l st.data → t.mask < 16 * G + 16 * f →
    st.pc = Host.addrOf (k + 137) →
    (∀ st1 G', Lp rt S σ0 R ctrl t m0 σ nb b G' (16 * G') u l st1.data → rest t (16 * G') = rest t (16 * (G + 1)) →
      Fulls (fun j ↦ t.ctrl (16 * G' + j)) 0 (reg st1.data .r14) → (reg st1.data .r14).toNat % 2 ^ 16 ≠ 0 →
      st1.pc = Host.addrOf (k + 144) → Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) →
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st
  | 0, G, st, h, hf, _, _ => absurd h.hG (by omega)
  | f + 1, G, st, h, hf, hpc, cont => by
    -- The next group has a bucket: a full one is left.
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h.left
    obtain ⟨hx1, hx2, hx3⟩ := mem_rest.mp hx
    have h0 := mask_ne he hx1 hx2
    have hG1 : 16 * (G + 1) ≤ t.mask := by omega
    have hw := blk_win (o := 24 * (t.mask + 1) + 16 * (G + 1)) (k := 16) he h.mid.base (old_mem he h0) (by decide)
      (by omega)
    have hal : (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1))).toNat % 16 = 0 := by
      have := (he.set.tab h0).align
      rw [ctrl_at, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine walkB hp he hS h.mid.base rfl
      (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)])
      (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) rfl (j := 0) (d := 8) w137 hpc
      (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ ⟨al16_ok rfl hal, trivial⟩
      (by decide +kernel) (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
    · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-16)) (Env.base_eq (n := 16) rfl).symm)
      refine h.rbp.trans ?_
      rw [ctrl_at, show BitVec.ofInt 64 (-16) = -BitVec.ofNat 64 16 from by decide, ← BitVec.sub_eq_add_neg,
        add_sub_ofNat (by omega), show 16 * (G + 1) - 16 = 16 * G by omega]
    -- The mask of the group's full bytes.
    have hold := h.mid.base.oldMem he h0
    have hgrp : GrpAt (envB m0 st.data [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)]
        (Host.addrOf (k + 0)).toBitVec) 1 (fun j ↦ t.ctrl (16 * (G + 1) + j)) := fun j hj ↦ by
      rw [Env.base_eq (n := 16) rfl, addr_add, Nat.add_assoc]
      exact hold.ctrlB _ (by omega)
    have lp : ∀ {S1 : SState}, Match (envB m0 st.data [(oldAt ctrl t +
        BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)] (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
        S1.reg .r12 = some (.reg .r12) → S1.reg .r15 = some (.reg .r15) → S1.reg .rdi = some (.reg .rdi) →
        S1.reg .rbx = some (.bin .add .W64 (.lit 16) (.reg .rbx)) →
        S1.reg .rbp = some (.bin .add .W64 (.lit 16) (.reg .rbp)) →
        Lp rt S σ0 R ctrl t m0 σ nb b (G + 1) (16 * (G + 1)) u l st1.data := fun hm e12 e15 edi ebx ebp ↦
      ⟨h.mid.keep he hB1 hoff, h.room, hG1, h.left, h.all, (hm.regs _ _ e12).trans h.r12, by
        refine (hm.regs _ _ ebx).trans ?_
        rw [add64]
        show BitVec.ofNat 64 16 + reg st.data .rbx = _
        rw [h.rbx, ← BitVec.ofNat_add, show 16 + 16 * G = 16 * (G + 1) by omega], by
        refine (hm.regs _ _ ebp).trans ?_
        rw [add64]
        show BitVec.ofNat 64 16 + reg st.data .rbp = _
        rw [h.rbp, BitVec.add_comm, addr_add, show 16 * G + 16 = 16 * (G + 1) by omega],
        (hm.regs _ _ e15).trans h.r15, (hm.regs _ _ edi).trans h.rdi⟩
    have x14 : ∀ {S1 : SState}, Match (envB m0 st.data [(oldAt ctrl t +
        BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)] (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
        S1.reg .r14 = some (.bin .merge .W16 (msk 1) (.bin .xor .W16 (msk 1) (.lit 18446744073709551615))) →
        (reg st1.data .r14).toNat % 2 ^ 16 = nlo ((msk 1).eval (envB m0 st.data [(oldAt ctrl t +
          BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)] (Host.addrOf (k + 0)).toBitVec)) := fun hm e ↦ by
      rw [show reg st1.data .r14 = _ from hm.regs _ _ e]
      exact mergeXor_lo _ _
    rcases List.mem_cons.mp hlf with rfl | hlf
    · -- An empty group.
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hz : nlo ((msk 1).eval (envB m0 st.data [(oldAt ctrl t +
          BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)] (Host.addrOf (k + 0)).toBitVec)) = 0 :=
        of_decide_eq_true ((xorZero _).symm.trans hc.1)
      have h14 := x14 hm (by decide +kernel)
      have hno := (nlo_fulls hgrp h14).none (h14.trans hz)
      have hr : rest t (16 * (G + 1)) = rest t (16 * (G + 1 + 1)) := rest_step (by omega) fun x h1 h2 ↦ by
        have := hno (x - 16 * (G + 1)) (by omega) (Nat.zero_le _)
        rwa [show 16 * (G + 1) + (x - 16 * (G + 1)) = x by omega] at this
      have h1 := lp hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
      refine at137 hp he hS f (G := G + 1) (st := st1) { h1 with
          left := by rw [← hr]; exact h1.left
          all := by rw [← hr]; exact h1.all
          r15 := by rw [← hr]; exact h1.r15 } (by omega) hpc1 fun st2 G' h2 h3 ↦ cont st2 G' h2 (h3.trans hr.symm)
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hz : nlo ((msk 1).eval (envB m0 st.data [(oldAt ctrl t +
          BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)), 16)] (Host.addrOf (k + 0)).toBitVec)) ≠ 0 :=
        of_decide_eq_false ((xorZero _).symm.trans hc.1)
      have h14 := x14 hm (by decide +kernel)
      exact cont st1 (G + 1) (lp hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)) rfl (nlo_fulls hgrp h14) (by rw [h14]; exact hz) hpc1

/-- **The loop's head.** -/
theorem at133 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Lp rt S σ0 R ctrl t m0 σ nb b G n u l st.data) {c : Nat} (hc : 16 * G + c = n)
    (hc16 : c ≤ 16) (hx : Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14))
    (hpc : st.pc = Host.addrOf (k + 133))
    (cont : ∀ st1 G i, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → reg st1.data .rdi = ctrl →
      (rest t (i + 1)).length < (rest t n).length → st1.pc = Host.addrOf (k + 147) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  refine walkB hp he hS h.mid.base rfl (Rs := []) (fun _ h ↦ nomatch h) rfl (j := 0) (d := 8) w133 hpc
    (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh hB1 hoff ↦ ?_
  have lp : ∀ {S1 : SState}, Match (envB m0 st.data [] (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
      (∀ r, r = .r12 ∨ r = .r15 ∨ r = .rdi ∨ r = .rbx ∨ r = .rbp → S1.reg r = some (.reg r)) →
      Lp rt S σ0 R ctrl t m0 σ nb b G n u l st1.data := fun hm e ↦
    { h with
      mid := h.mid.keep he hB1 hoff
      r12 := (hm.regs _ _ (e _ (by simp))).trans h.r12
      rbx := (hm.regs _ _ (e _ (by simp))).trans h.rbx
      rbp := (hm.regs _ _ (e _ (by simp))).trans h.rbp
      r15 := (hm.regs _ _ (e _ (by simp))).trans h.r15
      rdi := (hm.regs _ _ (e _ (by simp))).trans h.rdi }
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc1, hpc1⟩ := hh
    have h1 := lp hm fun r hr ↦ by rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    have e14 : reg st1.data .r14 = reg st.data .r14 := hm.regs .r14 _ rfl
    have hz : (reg st.data .r14).toNat % 2 ^ 16 ≠ 0 := of_decide_eq_false ((andZero _).symm.trans (not_true hc1.1))
    exact at144 hp he hS h1 hc (by rw [e14]; exact hx) (by rw [e14]; exact hz) hpc1 fun st2 i ↦ cont st2 G i
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc1, hpc1⟩ := hh
    have h1 := lp hm fun r hr ↦ by rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hz : (reg st.data .r14).toNat % 2 ^ 16 = 0 := of_decide_eq_true ((andZero _).symm.trans (not_false hc1.1))
    have hr : rest t n = rest t (16 * (G + 1)) := by
      refine rest_step (by omega) fun x h2 h3 ↦ ?_
      have := hx.none hz (x - 16 * G) (by omega) (by omega)
      rwa [show 16 * G + (x - 16 * G) = x by omega] at this
    have h1' : Lp rt S σ0 R ctrl t m0 σ nb b G (16 * (G + 1)) u l st1.data :=
      { h1 with
        left := by rw [← hr]; exact h1.left
        all := by rw [← hr]; exact h1.all
        r15 := by rw [← hr]; exact h1.r15 }
    refine at137 hp he hS (t.mask + 1) h1' (by omega) hpc1 fun st2 G' h2 h3 h4 h5 hpc2 ↦ ?_
    refine at144 hp he hS h2 (c := 0) (by omega) h4 h5 hpc2 fun st3 i h6 h7 h8 ↦ cont st3 G' i h6 h7 ?_
    rw [hr, ← h3]
    exact h8


/-! ## The probe of the new table -/

/-- What a walk that keeps `Cur`'s registers leaves. -/
theorem Cur.walk (he : Ent rt S σ0 ctrl t m0) (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data)
    {st1 : MachineState} (hB1 : Base rt S σ0 R ctrl t m0 σ (tabBlk nb b :: setBlk ctrl t) (exD ctrl t m0 b) 8 st1.data)
    (hoff : ∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p) {env : Env} {S1 : SState}
    (hm : Match env S1 st1.data) (hv : ∀ r, env.regs r = reg st.data r) (hk : (keepsAll [.rbx, .rbp, .r12, .r13, .r14,
      .r15] S1) = true) : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data :=
  h.next (h.mid.keep he hB1 hoff) fun r hr ↦ by
    refine (hm.regs r (.reg r) (of_decide_eq_true (List.all_eq_true.mp hk r ?_))).trans (hv r)
    cases r <;> first
      | (cases hr; done)
      | simp

/-- A range of the new table's block. -/
theorem Cur.new_win (he : Ent rt S σ0 ctrl t m0) (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) {o n : Nat}
    (hn : 0 < n) (ho : o + n ≤ 25 * b + 16) : ∀ r ∈ [((nb + BitVec.ofNat 64 o, n) : Blk)], Win S m0 st.data r :=
  fun r hr ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    exact blk_win he h.mid.base List.mem_cons_self hn ho

/-- A group of the new table's control bytes, in a walk's region 1. -/
theorem Cur.new_grp (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) {q : Nat} (hq : q ≤ b - 1)
    {ret : BitVec 64} :
    GrpAt (envB m0 st.data [(nb + BitVec.ofNat 64 (24 * b + q), 16)] ret) 1 (fun j ↦ u.ctrl (q + j)) := fun j hj ↦ by
  obtain ⟨x, hx, hx0⟩ := h.room.pow.four
  rw [Env.base_eq (n := 16) rfl, addr_add, Nat.add_assoc]
  exact h.mid.mem.ctrlB _ (by omega)

/-- **A group's mask is zero**, as `testl` checks it. -/
theorem mask_zero {env : Env} {f : Nat → UInt8} (hg : GrpAt env 1 f) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (msk 1) (msk 1)) (.lit 0)).eval env =
      decide (((msk 1).eval env).toNat = 0) :=
  andZero32 (Nat.lt_trans (msk_specials hg).1 (by decide))

/-- **The byte the slot's bucket has is full**, as `cmpb $0` and `jns` check it. -/
theorem slot_test {env : Env} {a : BitVec 64} {c : UInt8} (hb : env.regions[1]? = some (a, 1))
    (hc : env.mem0.get? a = some c) :
    (SBool.not (.msb .W8 (.bin .sub .W8 (.load 1 0 1) (.lit 0)))).eval env = decide (c.toNat < 0x80) := by
  have hl : env.load 1 0 1 = BitVec.ofNat 64 c.toNat := by
    have hlt := c.toNat_lt
    have hx : (BitVec.ofNat 64 c.toNat).toNat = c.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    have hw : WordAt env.mem0 a 1 (BitVec.ofNat 64 c.toNat).toNat := wordAt_of_bytes (by rw [hx]; exact hlt)
      fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, hc, byteOf, hx, Nat.mul_zero, Nat.pow_zero,
          Nat.div_one, UInt8.ofNat_toNat]
    rw [hx] at hw
    exact load_word (by rw [Env.base_eq hb]; exact BitVec.add_zero _) hw
  simp only [SBool.eval, Sym.eval, hl]
  have key : ∀ x : BitVec 8, (!(low .W8 (BinOp.apply .sub .W8 (BitVec.ofNat 64 x.toNat) (BitVec.ofNat 64 0))).msb) =
      decide (x.toNat < 0x80) := by decide
  have := key c.toBitVec
  exact this

/-- **The slot is found**: from `163`, the probe at a group `q` with a byte that is not full. -/
theorem at163 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) (hpr : Pr t b st.data) {q : Nat} (hq : q ≤ b - 1)
    (hcx : reg st.data .rcx = BitVec.ofNat 64 q) (hsp : Specials (fun j ↦ u.ctrl (q + j)) (reg st.data .rdx))
    (h0 : (reg st.data .rdx).toNat ≠ 0) (hpc : st.pc = Host.addrOf (k + 163))
    (cont : ∀ st1 s, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → Pr t b st1.data → s ≤ b - 1 → ¬ u.Full s →
      reg st1.data .rdx = BitVec.ofNat 64 s → reg st1.data .rdi = ctrl → st1.pc = Host.addrOf (k + 170) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  obtain ⟨x, hx, hx0⟩ := h.room.pow.four
  have hble := h.room.le
  have hum : u.mask = b - 1 := h.mid.fill.mask_eq
  have hne := h.not_full he
  obtain ⟨j, hj, hj16, hjs, -⟩ := hsp.first h0
  -- The slot's bucket, `(q + j) & mask`.
  refine walkB hp he hS h.mid.base rfl (Rs := []) (fun _ h ↦ nomatch h) rfl (j := 0) (d := 8) w163 hpc
    (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh hB1 hoff ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  have h1 := h.walk he hB1 hoff hm (fun _ ↦ rfl) (by decide +kernel)
  have hpr1 : Pr t b st1.data := ⟨(hm.regs .r8 _ rfl).trans hpr.1, (hm.regs .r9 _ rfl).trans hpr.2⟩
  have hs : (q + j) &&& (b - 1) ≤ b - 1 := Nat.and_le_right
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 ((q + j) &&& (b - 1)) := by
    refine (hm.regs .rdx _ rfl).trans ?_
    rw [and_eval, add64]
    show (reg st.data .rcx + UnOp.apply .ctz .W32 (reg st.data .rdx)) &&& reg st.data .r8 = _
    rw [hcx, hpr.1, ← ofNat_self (UnOp.apply .ctz .W32 (reg st.data .rdx)), hj, ← BitVec.ofNat_add,
      and_ofNat (by omega) (by omega)]
  -- Is it full.
  have hsb : st1.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + ((q + j) &&& (b - 1)))) =
      some (u.ctrl ((q + j) &&& (b - 1))) := h1.mid.mem.ctrlB _ (by omega)
  have hd1 : reg st1.data .r12 + reg st1.data .rdx = nb + BitVec.ofNat 64 (24 * b + ((q + j) &&& (b - 1))) := by
    rw [h1.r12, hdx, addr_add]
  refine walkB hp he hS h1.mid.base rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + ((q + j) &&& (b - 1))), 1)])
    (h1.new_win he (by decide) (by omega)) rfl (j := 0) (d := 8) w167 hpc1 (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) ⟨al0 rfl (add64.trans hd1), trivial⟩ trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st2 hh hB2 hoff2 ↦ ?_
  have htest := slot_test (env := envB m0 st1.data [(nb + BitVec.ofNat 64 (24 * b + ((q + j) &&& (b - 1))), 1)]
    (Host.addrOf (k + 0)).toBitVec) rfl hsb
  have hld : (Sym.load 0 72 8).eval (envB m0 st1.data [(nb + BitVec.ofNat 64 (24 * b + ((q + j) &&& (b - 1))), 1)]
      (Host.addrOf (k + 0)).toBitVec) = ctrl := h1.mid.base.fr.load (List.mem_append_left _ (by simp [exD]))
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- A small table: the first byte that is not full.
    obtain ⟨hm2, hc2, hpc2⟩ := hh
    have hfl : u.Full ((q + j) &&& u.mask) := by
      rw [hum]
      exact of_decide_eq_true (htest.symm.trans hc2.1)
    have hsm := small_of h.mid.fill.shape (by omega) hj16 hjs hfl
    have h2 := h1.walk he hB2 hoff2 hm2 (fun _ ↦ rfl) (by decide +kernel)
    have hpr2 : Pr t b st2.data := ⟨(hm2.regs .r8 _ rfl).trans hpr1.1, (hm2.regs .r9 _ rfl).trans hpr1.2⟩
    have hal : (nb + BitVec.ofNat 64 (24 * b + 0)).toNat % 16 = 0 := by
      have := h.room.align
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine walkB hp he hS h2.mid.base rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + 0), 16)])
      (h2.new_win he (by decide) (by omega)) rfl (j := 0) (d := 8) w209 hpc2 (by decide +kernel) trivial trivial
      (fun _ h ↦ nomatch h) ⟨al0 rfl h2.r12, trivial⟩ ⟨al16_ok rfl hal, trivial⟩ (by decide +kernel)
      (by decide +kernel) fun lf hlf st3 hh hB3 hoff3 ↦ ?_
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm3, -, hpc3⟩ := hh
    have hg0 := msk_specials (h2.new_grp (q := 0) (Nat.zero_le _) (ret := (Host.addrOf (k + 0)).toBitVec))
    obtain ⟨e, hem, hef⟩ := hne
    have hne0 : ((msk 1).eval (envB m0 st2.data [(nb + BitVec.ofNat 64 (24 * b + 0), 16)]
        (Host.addrOf (k + 0)).toBitVec)).toNat ≠ 0 := fun h0 ↦ by
      have := hg0.none h0 e (by omega)
      rw [Nat.zero_add] at this
      exact hef this
    obtain ⟨c, hc, -, hcs, hlow⟩ := hg0.first hne0
    simp only [Nat.zero_add] at hcs hlow
    obtain ⟨hcm, hcf⟩ := slot0_ok ⟨e, hem, hef⟩ hlow hcs
    refine cont st3 c (h2.walk he hB3 hoff3 hm3 (fun _ ↦ rfl) (by decide +kernel))
      ⟨(hm3.regs .r8 _ rfl).trans hpr2.1, (hm3.regs .r9 _ rfl).trans hpr2.2⟩ (by omega) hcf ?_
      ((hm3.regs .rdi _ rfl).trans ((hm2.regs .rdi _ rfl).trans hld)) hpc3
    refine (hm3.regs .rdx (.un .ctz .W32 (msk 1)) (by decide +kernel)).trans ?_
    rw [Sym.eval, ← ofNat_self (UnOp.apply .ctz .W32 _), hc]
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm2, hc2, hpc2⟩ := hh
    refine cont st2 _ (h1.walk he hB2 hoff2 hm2 (fun _ ↦ rfl) (by decide +kernel))
      ⟨(hm2.regs .r8 _ rfl).trans hpr1.1, (hm2.regs .r9 _ rfl).trans hpr1.2⟩ hs
      (of_decide_eq_false (htest.symm.trans hc2.1)) ((hm2.regs .rdx _ rfl).trans hdx) ((hm2.regs .rdi _ rfl).trans hld)
      hpc2

/-- **The probe's next groups.** Group `n` of the probe from `w` had no bucket that is not full; group `N` has one. -/
theorem at200 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S) {w N : Nat} (hN : N < 2 ^ 59)
    (hNs : ∃ j < 16, 0x80 ≤ (u.ctrl (u.probeAt w N + j)).toNat) : ∀ (f : Nat) {n : Nat} {st : MachineState},
    Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data → Pr t b st.data →
    reg st.data .rcx = BitVec.ofNat 64 (u.probeAt w n) → reg st.data .rsi = BitVec.ofNat 64 (16 * n + 16) →
    n < N → N ≤ n + f → st.pc = Host.addrOf (k + 200) →
    (∀ st1 q, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → Pr t b st1.data → q ≤ b - 1 →
      reg st1.data .rcx = BitVec.ofNat 64 q → Specials (fun j ↦ u.ctrl (q + j)) (reg st1.data .rdx) →
      (reg st1.data .rdx).toNat ≠ 0 → st1.pc = Host.addrOf (k + 163) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) →
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st
  | 0, n, st, _, _, _, _, h1, h2, _, _ => absurd h1 (by omega)
  | f + 1, n, st, h, hpr, hcx, hsi, h1, h2, hpc, cont => by
    have hble := h.room.le
    have hum : u.mask = b - 1 := h.mid.fill.mask_eq
    have hpn : u.probeAt w n ≤ u.mask := RawTable.probeAt_le u w n
    have hq : u.probeAt w (n + 1) ≤ b - 1 := hum ▸ RawTable.probeAt_le u w (n + 1)
    have hv : (reg st.data .rsi + reg st.data .rcx) &&& reg st.data .r8 = BitVec.ofNat 64 (u.probeAt w (n + 1)) := by
      rw [hsi, hcx, hpr.1, ← BitVec.ofNat_add, and_ofNat (by omega) (by omega)]
      congr 1
      show _ = (u.probeAt w n + 16 * n + 16) &&& u.mask
      rw [hum]
      congr 1
      omega
    refine walkB hp he hS h.mid.base rfl (Rs := [(nb + BitVec.ofNat 64 (24 * b + u.probeAt w (n + 1)), 16)])
      (h.new_win he (by decide) (by omega)) rfl (j := 0) (d := 8) w200 hpc (by decide +kernel) trivial trivial
      (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ trivial (by decide +kernel) (by decide +kernel)
      fun lf hlf st1 hh hB1 hoff ↦ ?_
    · rw [addS, add64, and_eval, addS, add64]
      show reg st.data .r12 + ((reg st.data .rsi + reg st.data .rcx) &&& reg st.data .r8) = _
      rw [hv, h.r12, addr_add]
    have hg := h.new_grp hq (ret := (Host.addrOf (k + 0)).toBitVec)
    have hz := mask_zero hg
    have rcx1 : ∀ {S1 : SState}, Match (envB m0 st.data [(nb + BitVec.ofNat 64 (24 * b + u.probeAt w (n + 1)), 16)]
        (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
        S1.reg .rcx = some (.bin .and .W64 (.bin .add .W64 (.reg .rsi) (.reg .rcx)) (.reg .r8)) →
        reg st1.data .rcx = BitVec.ofNat 64 (u.probeAt w (n + 1)) := fun hm e ↦ by
      refine (hm.regs _ _ e).trans ?_
      rw [and_eval, add64]
      exact hv
    rcases List.mem_cons.mp hlf with rfl | hlf
    · obtain ⟨hm, hc, hpc1⟩ := hh
      have e : reg st1.data .rdx = (msk 1).eval (envB m0 st.data
          [(nb + BitVec.ofNat 64 (24 * b + u.probeAt w (n + 1)), 16)] (Host.addrOf (k + 0)).toBitVec) :=
        hm.regs .rdx _ (by decide +kernel)
      exact cont st1 (u.probeAt w (n + 1)) (h.walk he hB1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
        ⟨(hm.regs .r8 _ rfl).trans hpr.1, (hm.regs .r9 _ rfl).trans hpr.2⟩ hq (rcx1 hm rfl)
        (by rw [e]; exact msk_specials hg)
        (by rw [e]; exact of_decide_eq_false (hz.symm.trans (not_true hc.1))) hpc1
    · rw [List.mem_singleton] at hlf
      subst hlf
      obtain ⟨hm, hc, hpc1⟩ := hh
      have hno := (msk_specials hg).none (of_decide_eq_true (hz.symm.trans (not_false hc.1)))
      have hnN : n + 1 ≠ N := fun e ↦ by
        subst e
        obtain ⟨j, hj, hjs⟩ := hNs
        exact absurd (hno j hj) (Nat.not_lt.mpr hjs)
      refine at200 hp he hS hN hNs f (n := n + 1) (h.walk he hB1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
        ⟨(hm.regs .r8 _ rfl).trans hpr.1, (hm.regs .r9 _ rfl).trans hpr.2⟩ (rcx1 hm rfl) ?_ (by omega) (by omega) hpc1
        cont
      refine (hm.regs .rsi _ rfl).trans ?_
      rw [add64]
      show BitVec.ofNat 64 16 + reg st.data .rsi = _
      rw [hsi, ← BitVec.ofNat_add]
      congr 1
      omega

/-- **The probe**, from the hash in RAX: a bucket of the new table that is not full. -/
theorem at155 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) (hpc : st.pc = Host.addrOf (k + 155))
    (cont : ∀ st1 s, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → Pr t b st1.data → s ≤ b - 1 → ¬ u.Full s →
      reg st1.data .rdx = BitVec.ofNat 64 s → reg st1.data .rdi = ctrl → st1.pc = Host.addrOf (k + 170) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hble := h.room.le
  have hum : u.mask = b - 1 := h.mid.fill.mask_eq
  obtain ⟨N, hN, hNs⟩ := exists_special h.mid.fill.shape (h.not_full he) (reg st.data .rax).toNat
  have hq : u.probeAt (reg st.data .rax).toNat 0 ≤ b - 1 := hum ▸ RawTable.probeAt_le u _ 0
  -- The first group, at `hash & mask`.
  have hld : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 40 8).eval (envB m0 st.data Rs ret) =
      BitVec.ofNat 64 (b - 1) := h.mid.base.fr.load (List.mem_append_left _ (by simp [exD]))
  have hld9 : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 16 8).eval (envB m0 st.data Rs ret) =
      BitVec.ofNat 64 t.mask := h.mid.base.fr.load (List.mem_append_left _ (by simp [exD]))
  have hv : reg st.data .rax &&& BitVec.ofNat 64 (b - 1) =
      BitVec.ofNat 64 (u.probeAt (reg st.data .rax).toNat 0) := by
    show _ = BitVec.ofNat 64 ((reg st.data .rax).toNat &&& u.mask)
    rw [hum, ← and_ofNat (BitVec.isLt _) (by omega), ofNat_self]
  refine walkB hp he hS h.mid.base rfl
    (Rs := [(nb + BitVec.ofNat 64 (24 * b + u.probeAt (reg st.data .rax).toNat 0), 16)])
    (h.new_win he (by decide) (by omega)) rfl (j := 0) (d := 8) w155 hpc (by decide +kernel) trivial trivial
    (fun _ h ↦ nomatch h) ⟨al0 rfl ?_, trivial⟩ trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh hB1 hoff ↦ ?_
  · rw [addS, add64, and_eval, hld]
    show reg st.data .r12 + (reg st.data .rax &&& BitVec.ofNat 64 (b - 1)) = _
    rw [hv, h.r12, addr_add]
  have hg := h.new_grp hq (ret := (Host.addrOf (k + 0)).toBitVec)
  have hz := mask_zero hg
  have rcx1 : ∀ {S1 : SState}, Match (envB m0 st.data
      [(nb + BitVec.ofNat 64 (24 * b + u.probeAt (reg st.data .rax).toNat 0), 16)] (Host.addrOf (k + 0)).toBitVec) S1
      st1.data → S1.reg .rcx = some (.bin .and .W64 (.reg .rax) (.load 0 40 8)) →
      reg st1.data .rcx = BitVec.ofNat 64 (u.probeAt (reg st.data .rax).toNat 0) := fun hm e ↦ by
    refine (hm.regs _ _ e).trans ?_
    rw [and_eval, hld]
    exact hv
  rcases List.mem_cons.mp hlf with rfl | hlf
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have hno := (msk_specials hg).none (of_decide_eq_true (hz.symm.trans hc.1))
    have hN0 : 0 ≠ N := fun e ↦ by
      subst e
      obtain ⟨j, hj, hjs⟩ := hNs
      exact absurd (hno j hj) (Nat.not_lt.mpr hjs)
    exact at200 hp he hS (N := N) (by omega) hNs N (n := 0)
      (h.walk he hB1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
      ⟨(hm.regs .r8 _ rfl).trans hld, (hm.regs .r9 _ rfl).trans hld9⟩ (rcx1 hm rfl) (hm.regs .rsi _ rfl) (by omega)
      (by omega) hpc1 fun st2 q h2 hpr2 hq2 hcx2 hs2 h02 hpc2 ↦ at163 hp he hS h2 hpr2 hq2 hcx2 hs2 h02 hpc2 cont
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have e : reg st1.data .rdx = (msk 1).eval (envB m0 st.data
        [(nb + BitVec.ofNat 64 (24 * b + u.probeAt (reg st.data .rax).toNat 0), 16)] (Host.addrOf (k + 0)).toBitVec) :=
      hm.regs .rdx _ (by decide +kernel)
    exact at163 hp he hS (h.walk he hB1 hoff hm (fun _ ↦ rfl) (by decide +kernel))
      ⟨(hm.regs .r8 _ rfl).trans hld, (hm.regs .r9 _ rfl).trans hld9⟩ hq (rcx1 hm rfl)
      (by rw [e]; exact msk_specials hg) (by rw [e]; exact of_decide_eq_false (hz.symm.trans hc.1)) hpc1 cont

/-! ## The hash -/

/-- **The bucket's string is hashed**: `hash_one` reads it and has no effect. -/
theorem at147 (hp : NativeRustcX64.Placed code k) (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) (hdi : reg st.data .rdi = ctrl)
    (hpc : st.pc = Host.addrOf (k + 147))
    (cont : ∀ st1, Cur rt S σ0 R ctrl t m0 σ nb b G i u l st1.data → st1.pc = Host.addrOf (k + 155) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st1) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hS' : 128 ≤ S := by omega
  have h0 := mask_ne he h.hi h.hf
  have hi := h.hi
  have hold := h.mid.base.oldMem he h0
  have hw := blk_win (o := 24 * (t.mask + 1 - 1 - i)) (k := 24) he h.mid.base (old_mem he h0) (by decide) (by omega)
  -- The bucket's address.
  have hbk : ctrl + -BitVec.ofNat 64 (24 * i) =
      oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) + BitVec.ofInt 64 24 := by
    rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add, ← BitVec.sub_eq_add_neg]
    conv => lhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
    rw [add_sub_ofNat (by omega)]
    congr 2
    omega
  refine walkB hp he hS' h.mid.base rfl
    (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)])
    (fun r hr ↦ by rw [List.mem_singleton] at hr; rw [hr]; exact hw) rfl (j := 155) (d := 0) w147 hpc
    (by decide +kernel) trivial trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial (by decide +kernel)
    (by decide +kernel) fun lf hlf st1 hh hB1 hoff ↦ ?_
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    show (addS (.reg .rdi) neg24).eval _ = _
    rw [addS, add64, neg24_eval (i := i) h.r13]
    show reg st.data .rdi + _ = _
    rw [hdi]
    exact hbk
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  -- The string's address and length.
  obtain ⟨-, w8, w16, -⟩ := hold.elems i (by omega) h.hf
  have e8 : reg st1.data .rdx = (t.key i).ptr := (hm.regs .rdx _ rfl).trans ((load_word (by
    rw [Env.base_eq (n := 24) rfl]) w8).trans (ofNat_self _))
  have e16 : reg st1.data .rcx = BitVec.ofNat 64 (t.key i).len := (hm.regs .rcx _ rfl).trans (load_word (by
    rw [Env.base_eq (n := 24) rfl]) w16)
  have hmem : t.key i ∈ setStrs t := List.mem_map.mpr ⟨i, by
    rw [← rest_zero]
    exact mem_rest.mpr ⟨hi, h.hf, Nat.zero_le _⟩, rfl⟩
  obtain ⟨hs1, hs2⟩ := he.strs _ hmem
  have hr1 := hB1.fr.rsp0
  have hc1 := hB1.body.callerBytes he.pre hr1 hS hs1 hs2
  have hlen : (BitVec.ofNat 64 (t.key i).len).toNat ≤ (t.key i).len := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  have hro : ReadOk S0 st1.data (t.key i).ptr (BitVec.ofNat 64 (t.key i).len).toNat :=
    ⟨fun j hj ↦ hc1.1 j (by omega), by have := hc1.2.1; unfold NoWrap at this ⊢; omega,
      fun j hj ↦ (hc1.2.2 j (by omega)).2⟩
  have hrt := hB1.body.rtPre he.pre he.ok.2.2 hr1 hS
  have hin := hB1.body.callerBytes he.pre hr1 hS he.init he.initOff
  refine Eventually.bind (Spec.apply hh1 hpc1.1 ⟨hrt.1, hB1.fr.df, by rw [e8, e16]; exact hro,
    hin.1, hin.2.1, fun i hi ↦ (hin.2.2 i hi).2⟩) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  have e := eff_of_noEffect hrt h3 h4
  obtain ⟨hB2, hf2⟩ := eff_next (b := 8) hB1.body hB1.fr he.pre he.ok.2.2 hS (fun _ h ↦ .inl h) (Nat.le_refl _) rfl rfl
    e h2 (L' := tabBlk nb b :: setBlk ctrl t) (.refl _) (fun _ h ↦ h.elim) fun _ _ _ h ↦ h
  have hthru : ∀ p, InBlks (tabBlk nb b :: setBlk ctrl t) p → st2.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hp ↦ blk_through he hB1.body hr1 hS e hp not_inBlks_nil id
  have hbase : Base rt S σ0 R ctrl t m0 σ (tabBlk nb b :: setBlk ctrl t) (exD ctrl t m0 b) 8 st2.data := by
    refine ⟨hB2, hf2, fun p hp ↦ Eq.trans ?_ (hB1.old p hp)⟩
    rcases hp with hp | ⟨x, hx, hp⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_off hp
      exact hdr_through he hB1.body hr1 hS e (fun _ h ↦ absurd h not_inBlks_nil) id hj
    · exact hthru p ⟨x, List.mem_cons_of_mem _ hx, hp⟩
  have hl := hB1.body.at_.2.1.2.2 _ (hB1.body.mem_live List.mem_cons_self)
  have hmid : Mid rt S σ0 R ctrl t m0 σ nb b (exD ctrl t m0 b) 8 u l st2.data := by
    refine ⟨hbase, h.mid.mem.agree fun o ho ↦ ?_, h.mid.fill⟩
    have hin : InBlks (tabBlk nb b :: setBlk ctrl t) (nb + BitVec.ofNat 64 o) :=
      ⟨_, List.mem_cons_self, inRange_at hl.2.1 ho⟩
    exact (hthru _ hin).trans (hoff _ (h.mid.base.safe he (.inr (.inr hin))))
  refine cont st2 (h.next hmid fun r hr ↦ (h3.2.1 r hr).trans (hm.regs r (.reg r) ?_)) (h1.trans hpc1.2)
  cases r <;> first
    | (cases hr; done)
    | rfl

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
