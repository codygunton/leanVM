module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Fin
public import ProverX64V3Clmul.Execute.SegRun.Worker.Kit
public import ProverX64V3Clmul.Execute.SegRun.Own.Win

/-!
# The outputs' drop (x86-64): the table of cuts and its steps

The cuts (`node`): the entry (0), the loop (1, output `i`'s first word), after the drop's call
(2). Their facts (`fact`): at the entry its state; at the loop and after the call, `Inv` with
outputs `0` to `i - 1` (or `i`) dropped and the ghosts of the buffer (31), the outputs left (32)
and output `i` (33). The measure `μ`: twice the outputs left, one more at the loop.

- `out_word`: output `i`'s first word at the loop, `-1` exactly for `None`;
- `loop_at`: a leaf's edge to the loop at output `i`;
- `exit_ret`, `exit_free`: the ends from a leaf with every output dropped;
- `next_or_end`: the next output or one of the ends, from the loop or after the call;
- `entry_at`, `entry_step`, `loop_step` (the drop's call by `OutDropSpec`), `after_step`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region Disjoint BlocksLive LiveSwap
  VecHdrAt)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunVec (code)

@[expose] public section

variable {T : Type}

/-- The cuts. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => loop
  | _ => after

/-- At the entry: the entry's state. -/
def Pe (c : Call T) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

/-- The loop's and the call's ghosts at output `i`: the buffer, the outputs left, output `i`. -/
structure LoopG (c : Call T) (g : Nat → BitVec 64) (i : Nat) : Prop where
  lt : i < c.n
  ptr : g 31 = c.h.ptr
  left : g 32 = BitVec.ofNat 64 (c.n - i)
  out : g 33 = slot c.h.ptr i

/-- At the loop: output `i`, outputs `0` to `i - 1` dropped. -/
def Pl [Kraken.Labels] (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i σ', LoopG c g i ∧ Inv c i σ' d

/-- After the drop's call: output `i` dropped too. -/
def Pa [Kraken.Labels] (c : Call T) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i σ', LoopG c g i ∧ Inv c (i + 1) σ' d

/-- The cuts' facts. -/
def fact [Kraken.Labels] (c : Call T) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c
  | 1 => Pl c
  | _ => Pa c

/-- No heap part: what differs is the invariant's. -/
def heap (_ : Nat) (_ : Nat → BitVec 64) (_ : BitVec 64) : Prop := False

/-- The measure: twice the outputs left, one more at the loop; the entry above all. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  match j with
  | 0 => 2 ^ 66
  | 1 => 2 * (g 32).toNat + 1
  | _ => 2 * (g 32).toNat

/-- The return `OutsDropSpec` asks for, or a stop. -/
def Q [Kraken.Labels] (c : Call T) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    OutsDropPost c.rt c.S c.σ c.h c.bl c.n c.m0 st.data) ∨ AtStop st

/-- **From cut `j` at `st`**: the return, a stop, or a cut of lower measure. -/
def Goal [Host] (k : Nat) (c : Call T) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize c.Out (heap j') (node j') (fact c j') g' st' ∧
      μ j' g' st'.data < μ j g st.data) st

end

public section

variable {T : Type}

/-! ## The blocks -/

theorem outsBlocks_sublist (bl : Nat → List Region) {i j : Nat} (h : i ≤ j) :
    (outsBlocks bl i).Sublist (outsBlocks bl j) := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hl | hl
    · rw [outsBlocks_succ]; exact (ih (by omega)).trans (List.sublist_append_left _ _)
    · rw [show i = j + 1 by omega]

namespace Call

variable [Kraken.Labels] {c : Call T}

/-- The blocks given back are pairwise apart. -/
theorem Entry.pairwise (he : c.Entry) :
    c.all.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := he.disj.2

/-- The outputs' blocks are pairwise apart. -/
theorem Entry.outs_pairwise (he : c.Entry) {j : Nat} (hj : j ≤ c.n) :
    (outsBlocks c.bl j).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
  he.pairwise.sublist ((outsBlocks_sublist c.bl hj).trans (List.sublist_append_right _ _))

/-- A block of output `i` is none of outputs `0` to `i - 1`'s. -/
theorem Entry.bl_not_done (he : c.Entry) {i : Nat} (hi : i < c.n) {b : Region} (hb : b ∈ c.bl i) :
    b ∉ outsBlocks c.bl i := fun hd ↦ by
  have hp := he.outs_pairwise (j := i + 1) hi
  rw [outsBlocks_succ, List.pairwise_append] at hp
  exact not_apart_self (he.pos b (outs_sub_all (Nat.succ_le_of_lt hi)
    (by rw [outsBlocks_succ]; exact List.mem_append_right _ hb))) (hp.2.2 b hd b hb)

/-- A byte of output `i`'s blocks is in none of outputs `0` to `i - 1`'s. -/
theorem Entry.bl_apart_done (he : c.Entry) {i : Nat} (hi : i < c.n) {b : Region} (hb : b ∈ c.bl i)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬InRegions (outsBlocks c.bl i) q := by
  rintro ⟨b', hb', hq'⟩
  have hp := he.outs_pairwise (j := i + 1) hi
  rw [outsBlocks_succ, List.pairwise_append] at hp
  have hap := hp.2.2 b' hb' b hb
  have hin : b ∈ c.all := outs_sub_all (Nat.succ_le_of_lt hi)
    (by rw [outsBlocks_succ]; exact List.mem_append_right _ hb)
  have hin' : b' ∈ c.all := outs_sub_all (Nat.le_of_lt hi) hb'
  obtain ⟨t, ht, rfl⟩ := inRange_addr hq
  exact Apart.not_inRange (Apart.symm' hap) (he.all_live hin).2.2 (he.all_live hin').2.2 ht hq'

/-- Output `i`'s blocks are live while outputs `0` to `i - 1` are dropped. -/
theorem Entry.bl_live (he : c.Entry) {i : Nat} (hi : i < c.n) {σ' : RtState} {d : MachineData}
    (hI : Inv c i σ' d) : BlocksLive σ' d.dmem (c.bl i) := fun b hb ↦ by
  have hin : b ∈ c.all := outs_sub_all (Nat.succ_le_of_lt hi)
    (by rw [outsBlocks_succ]; exact List.mem_append_right _ hb)
  obtain ⟨hl, hm, hnw⟩ := he.all_live hin
  exact ⟨(hI.live b).mpr (.inl ⟨hl, he.bl_not_done hi hb⟩), mapped_kept hI.kept hm, hnw⟩

/-- A byte of output `i`'s blocks is as at the entry while outputs `0` to `i - 1` are dropped. -/
theorem Entry.bl_same (he : c.Entry) {i : Nat} (hi : i < c.n) {b : Region} (hb : b ∈ c.bl i)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬c.Chg i q := by
  have hin : b ∈ c.all := outs_sub_all (Nat.succ_le_of_lt hi)
    (by rw [outsBlocks_succ]; exact List.mem_append_right _ hb)
  exact he.chg_not hin (fun q' hq' hin' ↦ he.bl_apart_done hi hb hin' hq') hq

/-- The buffer's capacity is not `0` when there are outputs. -/
theorem Entry.cap_ne (he : c.Entry) (hn : 0 < c.n) : c.h.cap ≠ 0 := fun h ↦ by
  have h1 : c.os.length ≤ c.h.cap.toNat := he.vec.2.2.2
  have h2 : c.h.cap.toNat = 0 := by rw [h]; rfl
  have hn' : 0 < c.os.length := hn
  omega

/-- The buffer's block is apart from the outputs'. -/
theorem Entry.blk_apart (he : c.Entry) (hcap : c.h.cap ≠ 0) {b : Region}
    (hb : b ∈ outsBlocks c.bl c.n) : Apart c.blk.1 c.blk.2 b.1 b.2 := by
  have hd := he.pairwise
  have hall : outsAll c.h c.bl c.os.length = c.blk :: outsBlocks c.bl c.n := c.all_cons hcap
  rw [show c.all = outsAll c.h c.bl c.os.length from rfl, hall, List.pairwise_cons] at hd
  exact hd.1 b hb

/-- **Output `i`'s byte `j`**: byte `584 i + j` of the buffer's block. -/
theorem Entry.slot_eq (he : c.Entry) {i j : Nat} (hi : i < c.n) (hj : j < outBytes) :
    slot c.h.ptr i + BitVec.ofNat 64 j = c.blk.1 + BitVec.ofNat 64 (outBytes * i + j) ∧
      outBytes * i + j < c.blk.2 := by
  have hcap : c.os.length ≤ c.h.cap.toNat := he.vec.2.2.2
  have hi' : i < c.os.length := hi
  refine ⟨addr_add _ _ _, ?_⟩
  show outBytes * i + j < outBytes * c.h.cap.toNat
  have : outBytes * (i + 1) ≤ outBytes * c.h.cap.toNat := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at this
  omega

/-- A byte of output `i` is none of what may have changed. -/
theorem Entry.slot_same (he : c.Entry) {i j : Nat} (hi : i < c.n) (hj : j < outBytes) {j' : Nat}
    (hj' : j' ≤ c.n) : ¬c.Chg j' (slot c.h.ptr i + BitVec.ofNat 64 j) := by
  have hcap := he.cap_ne (by omega)
  have hmem : c.blk ∈ c.all := by rw [c.all_cons hcap]; exact List.mem_cons_self ..
  obtain ⟨e, hlt⟩ := he.slot_eq hi hj
  rw [e]
  refine he.chg_not hmem (fun q ⟨b, hb, hq⟩ hin ↦ ?_) (inRange_of_lt _ hlt)
  have hb' := outsBlocks_mono hj' hb
  obtain ⟨t, ht, rfl⟩ := inRange_addr hq
  exact Apart.not_inRange (Apart.symm' (he.blk_apart hcap hb')) (he.all_live (outs_sub_all le_rfl hb')).2.2
    (he.all_live hmem).2.2 ht hin

/-- A byte of output `i` at the entry: data memory, none of the runtime's, off the stack, in none
of the outputs' blocks. -/
theorem Entry.slot_facts (he : c.Entry) {i j : Nat} (hi : i < c.n) (hj : j < outBytes) :
    (c.m0.dmem.get? (slot c.h.ptr i + BitVec.ofNat 64 j)).isSome ∧
      ¬c.σ.own (slot c.h.ptr i + BitVec.ofNat 64 j) ∧
      ¬scratchRet c.m0 (c.S + outsFrame) (slot c.h.ptr i + BitVec.ofNat 64 j) ∧
      ¬InRegions (outsBlocks c.bl c.n) (slot c.h.ptr i + BitVec.ofNat 64 j) := by
  have hcap := he.cap_ne (by omega)
  have hmem : c.blk ∈ c.all := by rw [c.all_cons hcap]; exact List.mem_cons_self ..
  obtain ⟨e, hlt⟩ := he.slot_eq hi hj
  rw [e]
  obtain ⟨h1, h2, h3⟩ := he.all_byte hmem hlt
  refine ⟨h1, h2, h3, fun ⟨b, hb, hq⟩ ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := inRange_addr hq
  exact Apart.not_inRange (Apart.symm' (he.blk_apart hcap hb)) (he.all_live (outs_sub_all le_rfl hb)).2.2
    (he.all_live hmem).2.2 ht (by rw [← ht']; exact inRange_of_lt _ hlt)

/-- The return address: on the stack with it, above the callees' stack. -/
theorem Entry.ret_facts (he : c.Entry) {i : Nat} (hi : i < 8) :
    scratchRet c.m0 (c.S + outsFrame) (rspOf c.m0 + BitVec.ofNat 64 i) ∧
      ¬InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)) c.S
        (rspOf c.m0 + BitVec.ofNat 64 i) := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + outsFrame ≤ (rspOf c.m0).toNat := r1
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + outsFrame) := r3
  have hiN : (rspOf c.m0 + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat + i :=
    Sym.toNat_add_ofNat _ _ (by omega)
  have hF : outsFrame = 48 := rfl
  unfold scratchRet
  rw [inRange_iff (by rw [r3']; omega), inRange_iff (by rw [r3']; omega), r3', hiN]
  omega

/-- The return address is none of the outer memory, and data memory at the entry. -/
theorem Entry.ret_not_out (he : c.Entry) {i : Nat} (hi : i < 8) :
    ¬(c.Out (rspOf c.m0 + BitVec.ofNat 64 i) ∨ Unm c.m0 (rspOf c.m0 + BitVec.ofNat 64 i)) := by
  obtain ⟨h1, h2⟩ := he.ret_facts hi
  intro hc
  unfold Call.Out Fr.Out at hc
  rcases hc with ((h | h) | h) | h
  · exact he.rt.2.2.2.1 _ h1 h
  · exact h2 h
  · obtain ⟨b, hb, hin⟩ := h
    exact he.scratch_not_live h1 (he.all_live (outs_sub_all le_rfl hb)).1 hin
  · obtain ⟨s1, s2, s3⟩ := he.rt.1
    have hm : (c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i)).isSome := by
      obtain ⟨t, ht, ht'⟩ := inRange_addr h1
      rw [ht']; exact s3 t ht
    unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    exact absurd hm (by decide)

end Call

/-! ## The ends -/

section
variable [Host] {k : Nat} {c : Call T}

/-- **A `ret` leaf** with every output dropped and the buffer's capacity `0`. -/
theorem exit_ret (he : c.Entry) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {j : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap j) A P g st)
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk frameSize A.toCut S (.var 16) lim0 = true) {σ' : RtState}
    (hI : Inv c c.n σ' st.data) (hcap : c.h.cap = 0) : Q c st' := by
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc hok
  have hW : writesWithin S lim0 = true := by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2
  have hI' := hI.keep he le_rfl (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun q hq ↦ frame_write he (region0 hA0 hA) hq) (hm.df.trans hI.df)
  exact .inl ⟨e1, e2, post_ret hI' e3 hcap⟩

/-- **A tail call of `free`** with every output dropped and the buffer's capacity not `0`. -/
theorem exit_free (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame)) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {j : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap j) A P g st)
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) (hd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ frameSize)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Kraken.label! "free")
    (hok : tailOk frameSize A.toCut S lim0 = true) {x : Sym} (hrdi : S.reg .rdi = some x)
    (hx : x.eval (A.envAt k g st.data) = c.h.ptr) {σ' : RtState}
    (hI : Inv c c.n σ' st.data) (hcap : c.h.cap ≠ 0) :
    Eventually (step1 Host.exe) (Q c) st' := by
  obtain ⟨r1, r2, -, -⟩ := he.ok.rsp_toNat
  have r1' : c.S + outsFrame ≤ (rspOf c.m0).toNat := r1
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  obtain ⟨t1, t2, t3, -⟩ := At2.tail hA hm hok hd
    ⟨by have : frameSize = outsFrame := rfl; omega, r2'⟩
    fun i hi h ↦ h.elim (fun h ↦ h.elim) (he.ret_not_out hi)
  have hW : writesWithin S lim0 = true := by
    simp only [tailOk, Bool.and_eq_true] at hok; exact hok.1.2
  have hI' := hI.keep he le_rfl (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun q hq ↦ frame_write he (region0 hA0 hA) hq) (hm.df.trans hI.df)
  have hr : reg st'.data .rdi = c.h.ptr := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi, hx]
  have hst : st' = ⟨st'.data, Kraken.label! "free"⟩ := by
    rw [← hpc]
  rw [hst]
  exact (post_free he hfree hI' t1 t2 t3 hr hcap).mono fun _ h ↦ .inl h


/-! ## The loop's cut -/

omit [Host] in
/-- The outputs' count is below `2 ^ 64`. -/
theorem Call.Entry.n_lt [Kraken.Labels] (he : c.Entry) : c.n < 2 ^ 64 := by
  have h1 : c.os.length ≤ c.h.cap.toNat := he.vec.2.2.2
  have h2 := c.h.cap.isLt
  exact Nat.lt_of_le_of_lt h1 h2

/-- **A leaf at the loop's cut** at output `i`, outputs `0` to `i - 1` dropped: the ghosts `σ`
give the buffer, the outputs left and output `i`. -/
theorem loop_at (he : c.Entry) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {j : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap j) A P g st)
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + loop.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A loop 3 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A loop) = true) {i : Nat} (hi : i < c.n)
    {σ' : RtState} (hI : Inv c i σ' st.data)
    (g31 : gOf σ (A.envAt k g st.data) 31 = c.h.ptr)
    (g32 : gOf σ (A.envAt k g st.data) 32 = BitVec.ofNat 64 (c.n - i))
    (g33 : gOf σ (A.envAt k g st.data) 33 = slot c.h.ptr i) :
    At2 k c.m0 frameSize c.Out (heap 1) loop (Pl c) (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hW : writesWithin S lim0 = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hI' := hI.keep he hi.le (hm.sameOutside_within hA.wf hW) (hm.kept_ro hA.wf)
    (fun q hq ↦ frame_write he (region0 hA0 hA) hq) (hm.df.trans hI.df)
  have h18 : ∀ q ∈ σ, 18 ≤ q.1 := by
    simp only [edgeOk2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.1.1.1.1.1
  have h17 : g' 17 = c.fr.base := by
    rw [hg', Own.gOf_lt h18 (by decide : 17 < 18)]; exact hA.fixed.base_eq
  have r3 : (loop.regions g')[3]? = some (g' 33, 8) := rfl
  refine hA.next hm hpc hok (fun r hr b n hb ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨i, σ', ⟨hi, g31, g32, g33⟩, hI'⟩
  · have hr4 : r < 4 := by have := regions_lt (B := loop.toCut) hb; simpa [loop, baseRs] using this
    obtain rfl : r = 3 := by omega
    rw [r3, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [g33]
    have hf := fun t (ht : t < 8) ↦ he.slot_facts hi (j := t) (by unfold outBytes; omega)
    obtain ⟨e7, h7⟩ := he.slot_eq hi (j := 0) (by decide)
    have hcap := he.cap_ne (by omega)
    have hmem : c.blk ∈ c.all := by rw [c.all_cons hcap]; exact List.mem_cons_self ..
    have hnwB := (he.all_live hmem).2.2
    have hlt8 : outBytes * i + 8 ≤ c.blk.2 := by
      have := (he.slot_eq hi (j := 7) (by decide)).2; omega
    have hsN : (slot c.h.ptr i).toNat = c.blk.1.toNat + outBytes * i := by
      unfold NoWrap at hnwB
      rw [show slot c.h.ptr i = c.blk.1 + BitVec.ofNat 64 (outBytes * i) from rfl]
      exact Sym.toNat_add_ofNat _ _ (by omega)
    refine ⟨fun t ht ↦ hI'.kept _ (hf t ht).1, ?_, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ t ht h ↦ ?_,
      fun h ↦ by cases h⟩
    · unfold NoWrap at hnwB ⊢; omega
    · have hr2 : r2 < 4 := by
        have := regions_lt (B := loop.toCut) hb2; simpa [loop, baseRs] using this
      have hr2' : r2 = 0 := by
        rcases hro with h | h
        · exact absurd (by simp [loop]) h
        · simp only [loop, List.mem_cons, List.not_mem_nil, or_false] at h; omega
      subst hr2'
      change (loop.regions g')[0]? = _ at hb2
      rw [show (loop.regions g')[0]? = some (g' 17, frameSize + 8) from rfl, h17,
        Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact Apart.symm' (apart_of_bytes (by decide) (by decide) fun t ht hin ↦
        (hf t ht).2.2.1 (he.ok.frame_scratch hin))
    · unfold Call.Out Fr.Out at h
      rcases h with (h | h) | h
      · exact (hf t ht).2.1 h
      · refine (hf t ht).2.2.1 ?_
        have h' : InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)) c.S
          (slot c.h.ptr i + BitVec.ofNat 64 t) := h
        unfold scratchRet InRange at *; omega
      · exact (hf t ht).2.2.2 h
  · simp only [loop, List.mem_singleton] at hq
    subst hq
    show g' 33 = (loop.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (loop.envAt k g' st'.data).regions[3]? = some (g' 33, 8) from r3),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]


/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] (c : Call T) : Nat → BitVec 64 :=
  entryG c.m0 frameSize (gotLabs ["free"])

omit [Host] in
theorem entry_regions [Kraken.Labels] (c : Call T) :
    entry.regions (gE c) =
      [(c.fr.base, frameSize + 8), (reg c.m0 .rdi, 24), (gotAddr "free", 8)] := rfl

omit [Host] in
/-- Each region of the entry's cut: not wrapping, data memory, none of it outer memory. -/
theorem entry_clean [Kraken.Labels] (he : c.Entry) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entry.regions (gE c))[r]? = some (b, n)) :
    NoWrap b n ∧ Mapped c.m0.dmem b n ∧ ∀ i < n, ¬c.Out (b + BitVec.ofNat 64 i) := by
  rw [entry_regions] at hr
  have hfree : "free" ∈ runtimeSyms := by decide
  match r, hr with
  | 0, hr =>
    cases hr
    have hc := he.ok.frame_clean
    refine ⟨hc.1, hc.2.1, fun i hi h ↦ ?_⟩
    rcases h with h | ⟨b, hb, hin⟩
    · exact hc.2.2 i hi h
    · exact he.scratch_not_live (he.ok.frame_scratch (inRange_of_lt _ hi))
        (he.all_live (Call.outs_sub_all le_rfl hb)).1 hin
  | 1, hr =>
    cases hr
    obtain ⟨hnw, -, hb⟩ := he.vecOk
    refine ⟨hnw, fun i hi ↦ (hb i hi).1, fun i hi h ↦ ?_⟩
    obtain ⟨-, hown, hscr, hall⟩ := hb i hi
    rcases h with (h | h) | h
    · exact hown h
    · refine hscr ?_
      have h' : InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)) c.S
        (reg c.m0 .rdi + BitVec.ofNat 64 i) := h
      unfold scratchRet InRange at *; omega
    · exact hall (inRegions_mono (fun b hb ↦ List.mem_append_right _ hb) h)
  | 2, hr =>
    cases hr
    have hc := he.ok.got_clean hfree
    refine ⟨hc.1, hc.2.1, fun i hi h ↦ ?_⟩
    rcases h with h | ⟨b, hb, hin⟩
    · exact hc.2.2 i hi h
    · exact he.rt.2.2.2.2.1.2.1 b (he.all_live (Call.outs_sub_all le_rfl hb)).1 "free" hfree i hi hin

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : c.Entry) :
    At2 k c.m0 frameSize c.Out (heap 0) entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  have hfree : "free" ∈ runtimeSyms := by decide
  refine At2.entry2 (P := Pe c) (H := heap 0) (k := k) (m0 := c.m0) (fsz := frameSize)
    (rest := [(Reg64.rdi.idx, 24)]) (labs := gotLabs ["free"]) (lw := gotWords 1 ["free"])
    (ret := 0) (ro := gotRo 1 1)
    ⟨fun r b n hr ↦ (entry_clean he (by exact hr)).1,
      fun r b n hr ↦ (entry_clean he (by exact hr)).2.1,
      fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
    (entryGot_words (fsz := frameSize) (rest := [(Reg64.rdi.idx, 24)]) (ret := 0)
      fun l hl i hi ↦ by
        simp only [List.mem_singleton] at hl
        subst hl
        exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 _ hfree).1 i hi)
    (fun r b n hr i hi ↦ (entry_clean he (by exact hr)).2.2 i hi) rfl
  change (entry.regions (gE c))[r]? = _ at hr
  change (entry.regions (gE c))[r']? = _ at hr'
  rw [entry_regions] at hr hr'
  have hro' : r ∉ ([2] : List Nat) := by exact hro
  obtain ⟨hnwV, hga, hbV⟩ := he.vecOk
  have fv : Apart c.fr.base (frameSize + 8) (reg c.m0 .rdi) 24 :=
    apart_of_bytes (by decide) (by decide) fun i hi hin ↦ (hbV i hi).2.2.1 (he.ok.frame_scratch hin)
  have fg := he.ok.frame_got hfree
  have vg : Apart (reg c.m0 .rdi) 24 (gotAddr "free") 8 :=
    apart_of_bytes (by decide) (by decide) fun i hi hin ↦ hga "free" hfree i hi hin
  match r, r', hr, hr' with
  | 0, 0, _, _ => exact absurd rfl hne
  | 0, 1, hr, hr' => cases hr; cases hr'; exact fv
  | 0, 2, hr, hr' => cases hr; cases hr'; exact fg
  | 1, 0, hr, hr' => cases hr; cases hr'; exact Apart.symm' fv
  | 1, 1, _, _ => exact absurd rfl hne
  | 1, 2, hr, hr' => cases hr; cases hr'; exact vg
  | 2, _, _, _ => exact absurd (by decide) hro'


/-! ## The steps -/

omit [Host] in
theorem cond_eq [Kraken.Labels] {E : Env} {a b : Sym} {bb : Bool}
    (h : (SBool.cmp .eq .W64 a b).eval E = bb) : a.eval E = b.eval E ↔ bb = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

omit [Host] in
theorem eval_and_self [Kraken.Labels] {E : Env} (a : Sym) :
    (Sym.bin .and .W64 a a).eval E = a.eval E := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]

omit [Host] in
/-- A count below `2 ^ 64` is `0` when its word is. -/
theorem ofNat_eq_zero {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this
  · rintro rfl; rfl

/-- The `Vec`'s words at the entry's cut. -/
theorem vec_loads (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap 0) entry (Pe c) g st) :
    (entry.envAt k g st.data).load 1 0 8 = c.h.cap ∧
      (entry.envAt k g st.data).load 1 8 8 = c.h.ptr ∧
      (entry.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 c.n := by
  have hd : st.data = c.m0 := hA.p
  set E := entry.envAt k g st.data with hE
  have b1 : E.base 1 = reg c.m0 .rdi := by
    rw [Env.base_eq (show E.regions[1]? = some (g Reg64.rdi.idx, 24) from rfl),
      hA.fixed.regs .rdi]
  have hmem : E.mem0 = c.m0.dmem := by rw [hE, ← hd]; rfl
  have v := he.vec
  refine ⟨?_, ?_, ?_⟩
  · rw [Worker.load_of (o := 0) b1 (by rw [hmem, BitVec.add_zero]; exact v.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [Worker.load_of (o := 8) b1 (by rw [hmem]; exact v.2.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · exact Worker.load_of (o := 16) b1 (by rw [hmem]; exact v.2.2.1)

/-- **The entry's step**: no outputs to the return or the tail call of `free`, else output `0`. -/
theorem entry_step (hp : Placed code k) (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap 0) entry (Pe c) g st) : Goal k c 0 g st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hokR, hokT, hrdiT, hokN, hcvN⟩ := ok_ent
  obtain ⟨lcap, lptr, llen⟩ := vec_loads he hA
  have hn64 := he.n_lt
  have hI0 : Inv c 0 c.σ st.data := by rw [hd]; exact Inv.start he
  have hlen : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8))
      (.lit 0)).eval (entry.envAt k g st.data) = b → (c.n = 0 ↔ b = true) := fun h ↦ by
    rw [← cond_eq h, eval_and_self]
    show c.n = 0 ↔ (entry.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 0
    rw [llen, ofNat_eq_zero hn64]
  have hcapc : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval
      (entry.envAt k g st.data) = b → (c.h.cap = 0 ↔ b = true) := fun h ↦ by
    rw [← cond_eq h]
    show c.h.cap = 0 ↔ (entry.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 0
    rw [lcap]; rfl
  refine At2.walk hp hA wEnt ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hn : c.n = 0 := (hlen hc.2.1).mpr rfl
    have hcap : c.h.cap = 0 := (hcapc hc.1).mpr rfl
    have hI : Inv c c.n c.σ st.data := by rw [hn]; exact hI0
    exact .done _ (.inl (exit_ret he hA rfl hm hpc hokR hI hcap))
  · have hn : c.n = 0 := (hlen hc.2.1).mpr rfl
    have hcap : c.h.cap ≠ 0 := fun h ↦ absurd ((hcapc hc.1).mp h) (by decide)
    have hI : Inv c c.n c.σ st.data := by rw [hn]; exact hI0
    exact (exit_free he hfree hA rfl (fun q hq ↦ by cases hq) hm hpc hokT hrdiT lptr hI hcap).mono
      fun _ h ↦ .inl h
  · have hn : c.n ≠ 0 := fun h ↦ absurd ((hlen hc.1).mp h) (by decide)
    have g32 : gOf σFirst (entry.envAt k g st.data) 32 = BitVec.ofNat 64 (c.n - 0) := by
      show (entry.envAt k g st.data).load 1 16 8 = _; rw [llen, Nat.sub_zero]
    have hB := loop_at he hA rfl hm hpc hokN hcvN (i := 0) (by omega) hI0 lptr g32
      (by show (entry.envAt k g st.data).load 1 8 8 = _; rw [lptr]; exact (BitVec.add_zero _).symm)
    refine .done _ (.inr ⟨1, _, hB, ?_⟩)
    show 2 * (gOf σFirst (entry.envAt k g st.data) 32).toNat + 1 < 2 ^ 66
    rw [g32, BitVec.toNat_ofNat]
    have := Nat.mod_lt (c.n - 0) (show 0 < 2 ^ 64 by decide)
    omega


/-! ## The loop's and the call's leaves -/

/-- The buffer's capacity, at a cut whose region 1 is the `Vec`. -/
theorem cap_load (he : c.Entry) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap j) A P g st)
    (hrs : A.rs[1]? = some (Reg64.rdi.idx, 24)) {i : Nat} (hi : i ≤ c.n) {σ' : RtState}
    (hI : Inv c i σ' st.data) : (A.envAt k g st.data).load 1 0 8 = c.h.cap := by
  have b1 : (A.envAt k g st.data).base 1 = reg c.m0 .rdi := by
    rw [Env.base_eq (show (A.envAt k g st.data).regions[1]? = some (g Reg64.rdi.idx, 24) by
      show (A.regions g)[1]? = _; rw [Cut.regions_get, hrs]; rfl), hA.fixed.regs .rdi]
  obtain ⟨-, -, hbV⟩ := he.vecOk
  have hw : WordAt st.data.dmem (reg c.m0 .rdi + BitVec.ofNat 64 0) 8 c.h.cap.toNat := by
    rw [BitVec.add_zero]
    refine Worker.wordAt_of_same he.vec.1 fun t ht ↦ hI.same _ fun h ↦ ?_
    obtain ⟨hm, hown, hscr, hall⟩ := hbV t (by omega)
    rcases h with h | h | h | h
    · exact hown h
    · exact hscr (Call.scratch_ret h)
    · exact hall (inRegions_mono (fun b hb ↦ Call.outs_sub_all hi hb) h)
    · unfold Unm at h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hm; exact absurd hm (by decide)
  rw [Worker.load_of b1 hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- The outputs left less one. -/
theorem left_sub [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hv : E.vars 32 = g 32)
    {i : Nat} (hg : LoopG c g i) :
    (Sym.bin .sub .W64 (.var 32) (.lit 1)).eval E = BitVec.ofNat 64 (c.n - (i + 1)) := by
  have hlt := hg.lt
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hv, hg.left, show c.n - i = (c.n - (i + 1)) + 1 by omega, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

omit [Host] in
/-- Output `i + 1`. -/
theorem out_next [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hv : E.vars 33 = g 33)
    {i : Nat} (hg : LoopG c g i) :
    (Sym.bin .add .W64 (.lit 584) (.var 33)).eval E = slot c.h.ptr (i + 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hv, hg.out]
  unfold slot outBytes
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **Output `i`'s first word** at the loop's cut: `-1` exactly for `None`. -/
theorem out_word (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState} {i : Nat}
    (hg : LoopG c g i)
    {σ' : RtState} (hI : Inv c i σ' st.data) :
    (loop.envAt k g st.data).load 3 0 8 = BitVec.ofNat 64 18446744073709551615 ↔
      c.os[i]'hg.lt = none := by
  have b3 : (loop.envAt k g st.data).base 3 = slot c.h.ptr i := by
    rw [Env.base_eq (show (loop.envAt k g st.data).regions[3]? = some (g 33, 8) from rfl), hg.out]
  have same : ∀ {v : Nat}, WordAt c.m0.dmem (slot c.h.ptr i) 8 v →
      WordAt st.data.dmem (slot c.h.ptr i + BitVec.ofNat 64 0) 8 v := fun h ↦ by
    rw [BitVec.add_zero]
    exact Worker.wordAt_of_same h fun t ht ↦ hI.same _ (he.slot_same hg.lt (by unfold outBytes; omega)
      hg.lt.le)
  have hs := he.slots i hg.lt
  cases ho : c.os[i]'hg.lt with
  | none =>
    rw [ho] at hs
    simp only [iff_true]
    exact Worker.load_of b3 (same hs)
  | some og =>
    obtain ⟨v, hv, hlt⟩ := he.cap i hg.lt og ho
    simp only [reduceCtorEq, iff_false]
    rw [Worker.load_of b3 (same hv)]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by decide)] at this
    omega


/-! ## The drop's call -/

/-- **The runtime's precondition at a call** from the frame's base, outputs `0` to `i - 1` dropped. -/
theorem Inv.rtPre (he : c.Entry) {i : Nat} (hi : i ≤ c.n) {σ' : RtState} {d : MachineData}
    (hI : Inv c i σ' d) (hd : rspOf d = c.fr.base) : RtPre c.rt c.S σ' d := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1' : c.S + outsFrame ≤ (rspOf c.m0).toNat := h1
  have h2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - outsFrame := h4
  refine ⟨⟨?_, ?_, fun t ht ↦ ?_⟩, hI.inv, hI.apart, fun p hp ↦
    he.scratch_not_own hi hI.own (he.ok.scratch_sub hd hp), hI.got,
    fun l hl t ht h ↦ he.rt.2.2.2.2.2 l hl t ht (he.ok.scratch_sub hd h)⟩
  · rw [hd, h4']; omega
  · rw [hd, h4']; omega
  · rw [hd, he.ok.base_sub]
    exact hI.kept _ (he.rt.1.2.2 t (by omega))

/-- A byte the drop of output `i` reads is as at the entry. -/
theorem out_same (he : c.Entry) {i : Nat} (hi : i < c.n) {σ' : RtState} {d : MachineData}
    (hI : Inv c i σ' d) {p : BitVec 64}
    (hp : InRange (slot c.h.ptr i) outBytes p ∨ InRegions (c.bl i) p ∨ c.K.reads p ∨
      InRegions c.K.ro p) :
    d.dmem.get? p = c.m0.dmem.get? p := by
  refine hI.same p ?_
  rcases hp with hp | ⟨b, hb, hp⟩ | hp | hp
  · obtain ⟨t, ht, rfl⟩ := inRange_addr hp
    exact he.slot_same hi ht hi.le
  · exact he.bl_same hi hb hp
  · obtain ⟨hm, hown, hscr, hall⟩ := he.reads p hp
    rintro (h | h | h | h)
    · exact hown h
    · exact hscr (Call.scratch_ret h)
    · exact hall (inRegions_mono (fun b hb ↦ Call.outs_sub_all hi.le hb) h)
    · unfold Unm at h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hm
      exact absurd hm (by decide)
  · obtain ⟨hm, hown, hscr, hall⟩ := he.roOk p hp
    rintro (h | h | h | h)
    · exact hown h
    · exact hscr (Call.scratch_ret h)
    · exact hall (inRegions_mono (fun b hb ↦ Call.outs_sub_all hi.le hb) h)
    · unfold Unm at h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hm
      exact absurd hm (by decide)

/-- **Output `i` at `d`**: an out holding `og` (`OutAt`) owning its blocks (`Heap`). -/
theorem out_at (he : c.Entry) {i : Nat} (hi : i < c.n) {og : ProverAsm.Model.Segments.SegOut}
    (ho : c.os[i]'hi = some og) {σ' : RtState} {d : MachineData} (hI : Inv c i σ' d) :
    (∃ x, OutAt d.dmem (slot c.h.ptr i) x og) ∧
      c.K.Heap d.dmem (slot c.h.ptr i) (slot c.h.ptr i + 288#64) (slot c.h.ptr i + 560#64)
        og.1 og.2.1 og.2.2 (c.bl i) := by
  have hs := he.slots i hi
  rw [ho] at hs
  obtain ⟨x, hx⟩ := hs
  have hh := he.heap i hi og ho
  have same := fun p hp ↦ out_same he hi hI (p := p) hp
  have sameRo := fun p (hp : InRegions c.K.ro p) ↦ same p (.inr (.inr (.inr hp)))
  refine ⟨⟨x, c.K.out_frame _ _ _ x og (c.bl i) hh hx (fun p hp ↦ same p (by tauto)) sameRo⟩, ?_⟩
  refine c.K.heap_move _ _ _ _ _ _ _ _ _ _ _ _ hh (fun t ht ↦ same _ (.inl (inRange_of_lt _ ?_)))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun p hp ↦ same p (.inr (.inl hp))) sameRo
  · unfold runBytes at ht; unfold outBytes; omega
  · rw [show slot c.h.ptr i + 288#64 = slot c.h.ptr i + BitVec.ofNat 64 288 from rfl, addr_add]
    exact same _ (.inl (inRange_of_lt _ (by unfold segBytes at ht; unfold outBytes; omega)))
  · rw [show slot c.h.ptr i + 560#64 = slot c.h.ptr i + BitVec.ofNat 64 560 from rfl, addr_add]
    exact same _ (.inl (inRange_of_lt _ (by unfold outBytes; omega)))

/-- Output `i`'s blocks are pairwise apart, not wrapping. -/
theorem bl_disj (he : c.Entry) {i : Nat} (hi : i < c.n) : Disjoint (c.bl i) := by
  have hsub : (c.bl i).Sublist c.all := by
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    refine List.Sublist.trans ?_ (outsBlocks_sublist c.bl (Nat.succ_le_of_lt hi))
    rw [outsBlocks_succ]; exact List.sublist_append_right _ _
  exact ⟨fun b hb ↦ he.disj.1 b (hsub.subset hb), he.disj.2.sublist hsub⟩


/-- **Output `i` and its blocks lie where its drop asks** (`OutPlace`), at a call from the frame's base:
the output in the buffer's block. -/
theorem out_place (he : c.Entry) {i : Nat} (hi : i < c.n) {σ' : RtState} {d : MachineData}
    (hI : Inv c i σ' d) (hd : rspOf d = c.fr.base) (hrdi : reg d .rdi = slot c.h.ptr i) :
    OutPlace σ' d c.S (c.bl i) := by
  have hcap := he.cap_ne (by omega)
  have hmem : c.blk ∈ c.all := by rw [c.all_cons hcap]; exact List.mem_cons_self ..
  obtain ⟨hl, -, hnw⟩ := he.all_live hmem
  have hsub : ∀ q, InRegions (c.bl i) q → InRegions (outsBlocks c.bl c.n) q :=
    fun q ⟨b, hb, hq⟩ ↦ ⟨b, mem_outsBlocks.mpr ⟨i, hi, hb⟩, hq⟩
  unfold OutPlace
  rw [hrdi]
  refine ⟨fun j hj ↦ hI.kept _ (he.slot_facts hi hj).1, ?_, fun l hl' j hj h ↦ ?_, fun p hp ↦ ?_,
    fun p hp h ↦ (he.all_in (inRegions_mono (fun b hb ↦ List.mem_append_right _ hb)
      (hsub p hp))).2.2 (he.ok.scratch_sub hd h)⟩
  · have h1 := (he.slot_eq hi (j := 583) (by decide)).2
    have hnw' : c.h.ptr.toNat + c.blk.2 ≤ 2 ^ 64 := hnw
    have e : (slot c.h.ptr i).toNat = c.h.ptr.toNat + outBytes * i :=
      Sym.toNat_add_ofNat _ _ (by omega)
    unfold NoWrap
    rw [e]
    unfold outBytes at h1 ⊢
    omega
  · obtain ⟨t, ht, e⟩ := inRange_addr h
    obtain ⟨e', hlt⟩ := he.slot_eq hi ht
    refine he.rt.2.2.2.2.1.2.1 c.blk hl l hl' j hj ?_
    rw [e, e']
    exact inRange_of_lt _ hlt
  · obtain ⟨j, hj, rfl⟩ := inRange_addr hp
    obtain ⟨h1, h2, h3, h4⟩ := he.slot_facts hi hj
    refine ⟨fun ho ↦ ?_, fun h ↦ h3 (he.ok.scratch_sub hd h), fun h ↦ h4 (hsub _ h)⟩
    rcases hI.own _ ho with h | h | h
    · exact h2 h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1
    · exact h4 (inRegions_mono (fun b hb ↦ outsBlocks_mono hi.le hb) h)

/-- **The loop's regions at the entry**: data memory. -/
theorem loop_mapped (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap 1) loop (Pl c) g st) {i : Nat} (hg : LoopG c g i)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (loop.regions g)[r]? = some (b, n)) :
    Mapped c.m0.dmem b n := by
  have hr4 : r < 4 := by have := regions_lt (B := loop.toCut) hr; simpa [loop, baseRs] using this
  have hfree : "free" ∈ runtimeSyms := by decide
  match r, hr4, hr with
  | 0, _, hr =>
    rw [show (loop.regions g)[0]? = some (g 17, frameSize + 8) from rfl, hA.fixed.base_eq] at hr
    cases hr; exact he.ok.frame_clean.2.1
  | 1, _, hr =>
    rw [show (loop.regions g)[1]? = some (g Reg64.rdi.idx, 24) from rfl, hA.fixed.regs .rdi] at hr
    cases hr; exact fun t ht ↦ (he.vecOk.2.2 t ht).1
  | 2, _, hr =>
    have hl := hA.m.labels (gotLabel "free") 2 rfl
    rw [Env.base_eq (show (loop.envAt k g st.data).regions[2]? = some (g 18, 8) from rfl)] at hl
    rw [show (loop.regions g)[2]? = some (g 18, 8) from rfl, hl] at hr
    cases hr; exact (he.ok.got_clean hfree).2.1
  | 3, _, hr =>
    rw [show (loop.regions g)[3]? = some (g 33, 8) from rfl, hg.out] at hr
    cases hr; exact fun t ht ↦ (he.slot_facts hg.lt (by unfold outBytes; omega)).1

/-- **The runtime's footprint at the drop's call**, its `RtPost` with output `i`'s blocks given. -/
def foot (c : Call T) (i : Nat) (σ' : RtState) (d1 : MachineData) (a : BitVec 64) : Prop :=
  σ'.own a ∨ scratch d1 c.S a ∨ InRegions (c.bl i) a ∨ (d1.dmem.get? a).isNone

/-- The footprint is outer memory or was not data memory at the entry. -/
theorem foot_out (he : c.Entry) {i : Nat} (hi : i < c.n) {σ' : RtState} {d : MachineData}
    (hI : Inv c i σ' d) (hd : rspOf d = c.fr.base) {a : BitVec 64} (h : foot c i σ' d a) :
    c.Out a ∨ Unm c.m0 a := by
  have sub : ∀ {j}, j ≤ c.n → InRegions (outsBlocks c.bl j) a → c.Out a := fun hj h ↦
    .inr (inRegions_mono (fun b hb ↦ outsBlocks_mono hj hb) h)
  rcases h with h | h | h | h
  · rcases hI.own a h with h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inr h
    · exact .inl (sub hi.le h)
  · exact .inl (.inl (he.ok.scratch_out hd h))
  · exact .inl (sub (Nat.succ_le_of_lt hi)
      (inRegions_mono (fun b hb ↦ by rw [outsBlocks_succ]; exact List.mem_append_right _ hb) h))
  · exact .inr (unm_of_kept hI.kept h)


/-! ## The loop's and the call's steps -/

/-- **The next output or the end**, outputs `0` to `i` dropped, from a leaf of the loop or after
the call: the return or the tail call of `free` when `i` was the last, else output `i + 1`. -/
theorem next_or_end (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame))
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap j) A P g st)
    (hA0 : A.rs.take 1 = [(17, frameSize + 8)]) (hA1 : A.rs[1]? = some (Reg64.rdi.idx, 24))
    {i : Nat} (hg : LoopG c g i) {σ' : RtState} (hI : Inv c (i + 1) σ' st.data)
    (hμ : 2 * (c.n - i) ≤ μ j g st.data)
    {S0 S1 S2 : SState}
    (hokR : exitOk frameSize A.toCut S0 (.var 16) lim0 = true)
    (hokT : tailOk frameSize A.toCut S1 lim0 = true) (hrdiT : S1.reg .rdi = some (.var 31))
    (hokN : edgeOk2 σNext A loop 3 S2 lim0 = true)
    (hcvN : (A.dirty ++ lim0).all (covered σNext [] A loop) = true)
    (hdirty : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ frameSize)
    (h32 : (A.envAt k g st.data).vars 32 = g 32) (h33 : (A.envAt k g st.data).vars 33 = g 33)
    (h31 : (A.envAt k g st.data).vars 31 = g 31) :
    (∀ st', Match (A.envAt k g st.data) S0 st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)) →
      (A.envAt k g st.data).load 1 0 8 = 0#64 → c.n = i + 1 → Q c st') ∧
    (∀ st', Match (A.envAt k g st.data) S1 st'.data → st'.pc = Kraken.label! "free" →
      c.h.cap ≠ 0 → c.n = i + 1 → Eventually (step1 Host.exe) (Q c) st') ∧
    (∀ st', Match (A.envAt k g st.data) S2 st'.data → st'.pc = Host.addrOf (k + loop.i) →
      i + 1 < c.n → ∃ g', At2 k c.m0 frameSize c.Out (heap 1) loop (Pl c) g' st' ∧
        μ 1 g' st'.data < μ j g st.data) := by
  have hn64 := he.n_lt
  refine ⟨fun st' hm hpc hcap hlast ↦ ?_, fun st' hm hpc hcap hlast ↦ ?_,
    fun st' hm hpc hlt ↦ ?_⟩
  · have hcap' : c.h.cap = 0 := by rw [← cap_load he hA hA1 (by omega) hI]; exact hcap
    have hI' : Inv c c.n σ' st.data := by rw [hlast]; exact hI
    exact exit_ret he hA hA0 hm hpc hokR hI' hcap'
  · have hI' : Inv c c.n σ' st.data := by rw [hlast]; exact hI
    exact exit_free he hfree hA hA0 hdirty hm hpc hokT hrdiT (h31.trans hg.ptr)
      hI' hcap
  · have g32 : gOf σNext (A.envAt k g st.data) 32 = BitVec.ofNat 64 (c.n - (i + 1)) :=
      left_sub h32 hg
    refine ⟨_, loop_at he hA hA0 hm hpc hokN hcvN hlt hI (h31.trans hg.ptr) g32
      (out_next h33 hg), ?_⟩
    show 2 * (gOf σNext (A.envAt k g st.data) 32).toNat + 1 < _
    rw [g32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega


omit [Host] in
/-- The test whether output `i` is the last. -/
theorem cond_last [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hv : E.vars 32 = g 32)
    {i : Nat} (hg : LoopG c g i) (hn : c.n < 2 ^ 64) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 32) (.lit 1)) (.lit 0)).eval E = b) :
    c.n = i + 1 ↔ b = true := by
  rw [← cond_eq h, left_sub hv hg]
  show _ ↔ BitVec.ofNat 64 (c.n - (i + 1)) = BitVec.ofNat 64 0
  rw [ofNat_eq_zero (by omega)]
  have := hg.lt
  omega

omit [Host] in
/-- The test of the buffer's capacity. -/
theorem cond_cap [Kraken.Labels] {E : Env} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval E = b) :
    E.load 1 0 8 = 0#64 ↔ b = true := cond_eq h

/-- **After the drop's call**: the next output or the end. -/
theorem after_step (hp : Placed code k) (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap 2) after (Pa c) g st) : Goal k c 2 g st := by
  obtain ⟨hokR, hokT, hrdiT, hokN, hcvN⟩ := ok_after
  obtain ⟨i, σ', hg, hI⟩ := hA.p
  have hn64 := he.n_lt
  have h32 : (g 32).toNat = c.n - i := by
    rw [hg.left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcl := cap_load he hA rfl (Nat.succ_le_of_lt hg.lt) hI
  obtain ⟨eR, eT, eN⟩ := next_or_end he hfree hA rfl rfl hg hI
    (show 2 * (c.n - i) ≤ 2 * (g 32).toNat by rw [h32]) hokR hokT hrdiT hokN hcvN
    (fun q hq ↦ by simp only [after, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩)
    rfl rfl rfl
  refine At2.walk hp hA wAfter ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inl (eR st' hm hpc ((cond_cap hc.1).mpr rfl)
      ((cond_last rfl hg hn64 hc.2.1).mpr rfl)))
  · have hcap : c.h.cap ≠ 0 := fun h ↦ absurd ((cond_cap hc.1).mp (hcl.trans h)) (by decide)
    exact (eT st' hm hpc hcap ((cond_last rfl hg hn64 hc.2.1).mpr rfl)).mono fun _ h ↦ .inl h
  · have hlt : i + 1 < c.n := by
      have := (cond_last rfl hg hn64 hc.1).not.mpr (by decide); have := hg.lt; omega
    obtain ⟨g', hB, hμ⟩ := eN st' hm hpc hlt
    exact .done _ (.inr ⟨1, g', hB, hμ⟩)

/-- **At the loop**: the drop of output `i` if `Some`, else the next output or the end. -/
theorem loop_step (hp : Placed code k) (he : c.Entry) (hfree : FreeSpec c.rt (c.S + outsFrame))
    (hdrop : OutDropSpec c.K c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap 1) loop (Pl c) g st) : Goal k c 1 g st := by
  obtain ⟨hokR, hokT, hrdiT, hokN, hcvN, hokC, hcvC, hrspC, hrdiC⟩ := ok_loop
  obtain ⟨i, σ', hg, hI⟩ := hA.p
  have hi := hg.lt
  have hn64 := he.n_lt
  set E := loop.envAt k g st.data with hE
  have h32 : (g 32).toNat = c.n - i := by
    rw [hg.left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hword : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.load 3 0 8) (.lit 18446744073709551615)).eval E
      = b → (c.os[i]'hi = none ↔ b = true) := fun h ↦ by
    rw [← out_word he hg hI, ← cond_eq h]; rfl
  -- a `None` output: past it
  have hnone : c.os[i]'hi = none → Inv c (i + 1) σ' st.data := fun h ↦
    hI.skip (he.noneBl i hi h)
  refine At2.walk hp hA wLoop ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hI' := hnone ((hword hc.2.2.1).mpr rfl)
    obtain ⟨eR, -, -⟩ := next_or_end he hfree hA rfl rfl hg hI'
      (show 2 * (c.n - i) ≤ 2 * (g 32).toNat + 1 by rw [h32]; omega) hokR hokT hrdiT hokN hcvN
      (fun q hq ↦ by simp only [loop, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩)
      rfl rfl rfl
    exact .done _ (.inl (eR st' hm hpc ((cond_cap hc.1).mpr rfl)
      ((cond_last rfl hg hn64 hc.2.1).mpr rfl)))
  · have hI' := hnone ((hword hc.2.2.1).mpr rfl)
    obtain ⟨-, eT, -⟩ := next_or_end he hfree hA rfl rfl hg hI'
      (show 2 * (c.n - i) ≤ 2 * (g 32).toNat + 1 by rw [h32]; omega) hokR hokT hrdiT hokN hcvN
      (fun q hq ↦ by simp only [loop, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩)
      rfl rfl rfl
    have hcl := cap_load he hA rfl (Nat.succ_le_of_lt hi) hI'
    have hcap : c.h.cap ≠ 0 := fun h ↦ absurd ((cond_cap hc.1).mp (hcl.trans h)) (by decide)
    exact (eT st' hm hpc hcap ((cond_last rfl hg hn64 hc.2.1).mpr rfl)).mono fun _ h ↦ .inl h
  · have hI' := hnone ((hword hc.2.1).mpr rfl)
    obtain ⟨-, -, eN⟩ := next_or_end he hfree hA rfl rfl hg hI'
      (show 2 * (c.n - i) ≤ 2 * (g 32).toNat + 1 by rw [h32]; omega) hokR hokT hrdiT hokN hcvN
      (fun q hq ↦ by simp only [loop, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩)
      rfl rfl rfl
    have hlt : i + 1 < c.n := by
      have := (cond_last rfl hg hn64 hc.1).not.mpr (by decide); omega
    obtain ⟨g', hB, hμ⟩ := eN st' hm hpc hlt
    exact .done _ (.inr ⟨1, g', hB, hμ⟩)
  · -- `Some`: `drop_glue::<Out>` of output `i`
    have hm : Match E wLoop.S3 st1.data := hm
    have hne : c.os[i]'hi ≠ none := fun h ↦ absurd ((hword hc.1).mp h) (by decide)
    obtain ⟨og, ho⟩ := Option.ne_none_iff_exists'.mp hne
    have h0 := region0 (B := loop) rfl hA
    have hW := Own.callOk2_within hokC
    have hI1 : Inv c i σ' st1.data := hI.keep he hi.le (hm.sameOutside_within hA.wf hW)
      (hm.kept_ro hA.wf) (fun q hq ↦ frame_write he h0 (by
        obtain ⟨p, hp', b, sz, hb, q1, q2⟩ := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl <;>
          refine ⟨(0, 0, frameSize), List.mem_singleton_self _, b, sz, hb, ?_, ?_⟩ <;>
          simp only [frameSize] at q1 q2 ⊢ <;> omega)) (hm.df.trans hI.df)
    have hd1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrspC,
        show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = slot c.h.ptr i := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ hrdiC]; exact hg.out
    obtain ⟨hout, hheap⟩ := out_at he hi ho hI1
    have hPc : RtPre c.rt c.S σ' st1.data ∧ st1.data.df = false ∧
        (∃ x, OutAt st1.data.dmem (reg st1.data .rdi) x og) ∧
        c.K.Heap st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdi + 288#64)
          (reg st1.data .rdi + 560#64) og.1 og.2.1 og.2.2 (c.bl i) ∧
        BlocksLive σ' st1.data.dmem (c.bl i) ∧ Disjoint (c.bl i) ∧
        OutPlace σ' st1.data c.S (c.bl i) := by
      have hpl := out_place he hi hI1 hd1 hrdi
      rw [hrdi]
      exact ⟨Inv.rtPre he hi.le hI1 hd1, hI1.df, hout, hheap, he.bl_live hi hI1, bl_disj he hi, hpl⟩
    have hpc' : Stop.Ok E k st1 (.call ExecuteRunVec2.entryLabel 23) := hpc
    have hspec := (hdrop σ' og (c.bl i)).orStop
    unfold SpecOrStop at hspec
    refine (At2.callS (Stp := AtStop) (B := after) (P' := Pa c) (H' := heap 2) hA hm hpc'
      (Pc := fun m ↦ RtPre c.rt c.S σ' m ∧ m.df = false ∧
        (∃ x, OutAt m.dmem (reg m .rdi) x og) ∧
        c.K.Heap m.dmem (reg m .rdi) (reg m .rdi + 288#64) (reg m .rdi + 560#64)
          og.1 og.2.1 og.2.2 (c.bl i) ∧ BlocksLive σ' m.dmem (c.bl i) ∧ Disjoint (c.bl i) ∧
          OutPlace σ' m c.S (c.bl i))
      (Qc := fun m m' ↦ ∃ σ'', RtPost c.rt c.S σ' σ'' (InRegions (c.bl i)) m m' ∧
        LiveSwap σ' σ'' (c.bl i) [] ∧ m'.df = false ∧ HoleKept m m')
      hspec hPc rfl (σ := []) (res := []) (resM := []) (p := 3)
      (lim := [(0, 0, 8), (0, 0, frameSize)]) (clim := []) (cp := [])
      (Rc := foot c i σ' st1.data) hokC fun st2 ⟨σ'', hpost, hsw, hdf2, _⟩ ↦ ?_).mono
      fun st2 h ↦ h.elim (fun h ↦ .inr ⟨2, _, h, ?_⟩) fun h ↦ .inl (.inr h)
    · have hgg : ∀ j, gC [] [] [] E st2.data j = g j := fun _ ↦ rfl
      refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl h), fun a h ↦ foot_out he hi hI1 hd1 h,
          fun r b n hr t ht h ↦ ?_, hpost.1.2, hpost.1.1⟩,
        (fun x hx ↦ by cases hx), fresh2_none (by decide), (fun q hq ↦ by cases hq),
        (fun q hq ↦ by cases hq), fun a h ↦ ?_,
        ⟨i, σ'', ⟨hi, (hgg 31).trans hg.ptr, (hgg 32).trans hg.left, (hgg 33).trans hg.out⟩,
          hI1.drop he hd1 hpost hsw hdf2⟩⟩
      · have hno := hA.outer r b n hr (by simp [loop]) t ht
        have hmap := loop_mapped he hA hg hr t ht
        rcases foot_out he hi hI1 hd1 h with h | h
        · exact hno h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none] at h; rw [h] at hmap
          exact absurd hmap (by decide)
      · rw [List.append_nil] at h
        rcases h with h | h
        · exact .inl (covered_all (gC_gok _ _ _ _ _) hcvC h)
        · exact h.elim
    · show 2 * (gC [] [] [] E _ 32).toNat < 2 * (g 32).toNat + 1
      show 2 * (g 32).toNat < _
      omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Outs
