module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Kit

/-!
# A call of `memmove` or `memcpy` from the blocks loop

`mem_call`: at a leaf of a walk from a cut `A` of the blocks loop, the function holding the extra
blocks `ex` (`BlkG`), the walk having written the frame and `ex`'s blocks (`lim`), a call of
`memmove(dst, src, n)` (`MemmoveSpec`) or `memcpy` (`MemcpySpec`), `dst` and `src` inside regions of
`A` past the base ones (in `ex`'s blocks), returns to the cut `B`. The function holds the same
blocks; from the call's memory, memory changed only on the stack and in the `n` bytes from `dst`,
which hold the `n` bytes that were at `src`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-- `memcpy`'s postcondition is `memmove`'s. -/
theorem memcpyPost_eq : MemcpyPost = MemmovePost := rfl

/-- A stack of `S` bytes below RSP is one of none. -/
theorem stackOk_zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, h2, fun i hi ↦ ?_⟩
  have := h3 (S + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
    rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)] at this

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A call of `memmove` or `memcpy` from the blocks loop**: from cut `A` (the base regions, then
regions inside the extra blocks `ex`), the destination the `n` bytes at `od` of region `q`, the
source the `n` bytes at `os` of region `q'`; the call at a walk's leaf returns to `B` (no new
region). The walk wrote the frame and bytes of `ex`'s blocks (`hlimR`). The contract's
precondition `Pc` follows from `memmove`'s (`hpc'`). -/
theorem mem_call (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) {l : Label}
    {Pc : MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc fun m m' ↦ UpToScratch Sc MemmovePost m m' ∧ m'.df = false)
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hb : BlkG rt r cj ex g st.data) (hrs : A.rs.take 11 = baseRs)
    (hlab : A.labels = labsIdx) (hext : ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions ex (b + BitVec.ofNat 64 i))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call l B.i))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true)
    (hlimR : ∀ a, InLim (A.envAt r.k g st.data) lim a →
      InLim (A.envAt r.k g st.data) [(0, 0, fsz)] a ∨ InRegions ex a)
    {q q' : Nat} {bq bs : BitVec 64} {nq ns n od os : Nat}
    (hq : (A.regions g)[q]? = some (bq, nq)) (hq11 : 11 ≤ q)
    (hq' : (A.regions g)[q']? = some (bs, ns))
    (hdst : reg st1.data .rdi = bq + BitVec.ofNat 64 od)
    (hsrc : reg st1.data .rsi = bs + BitVec.ofNat 64 os)
    (hn : (reg st1.data .rdx).toNat = n) (hn0 : 0 < n) (hod : od + n ≤ nq) (hos : os + n ≤ ns)
    (hpc' : MemmovePre Sc st1.data → DataRule rt (CopyMem Sc st1.data) st1.data → Pc st1.data)
    {σc : List (Nat × Sym)} {p : Nat}
    (hok : callOk2 σc [] [] A B p Sy lim [(q, od, od + n)] [] = true)
    (hcov : (A.dirty ++ [(0, 0, fsz)]).all (covered σc [] A B) = true)
    (hp : B.rs.length ≤ p) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hP : ∀ d2 : MachineData, BlkG rt r cj ex g d2 →
      SameOutside st1.data.dmem d2.dmem
        (fun a ↦ scratchRet r.m0 S a ∨ InRange (bq + BitVec.ofNat 64 od) n a) →
      (∀ i < n, d2.dmem.get? (bq + BitVec.ofNat 64 (od + i)) =
        st1.data.dmem.get? (bs + BitVec.ofNat 64 (os + i))) →
      P' (gC σc [] [] (A.envAt r.k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ r.At S B P' (gC σc [] [] (A.envAt r.k g st.data) st2.data) st2) st1 := by
  obtain ⟨hpl, hpre⟩ := hr
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt r.k g st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  have hk01 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf1 : st1.data.df = st.data.df := hm.df
  have hk1 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  -- a byte the walk wrote: on the stack or in `ex`'s blocks
  have hlimS : ∀ a, InLim (A.envAt r.k g st.data) lim a → scratchRet r.m0 S a ∨ InRegions ex a :=
    fun a h => (hlimR a h).imp (Coll.lim0_scratch hpre hS hA hc0) id
  have hrt1 := Coll.RtIn.write hpre hrt hs1 hk01 hdf1 fun a h => (hlimS a h).imp id
    fun ⟨x, hx, hin⟩ => ⟨x, List.mem_append_right _ hx, hin⟩
  obtain ⟨σ, hrtA⟩ := rtIn_iff.mp hrt1
  have hrtA0 := hrtA
  obtain ⟨hdfσ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrtA0
  have hrsp1 := Err.rsp_call hA hc0 hm hrsp
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex with hnb
  -- the regions past the base ones: in held blocks, off the stack
  have hheld : ∀ {q b m}, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      ∃ x ∈ nb, InRange x.1 x.2 (b + BitVec.ofNat 64 i) := fun hq hb' i hi => by
    obtain ⟨x, hx, hin⟩ := hext _ _ _ hq hb' i hi
    exact ⟨x, List.mem_append_right _ hx, hin⟩
  have hoff : ∀ {q b m}, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      ¬scratchRet r.m0 S (b + BitVec.ofNat 64 i) := fun hq hb' i hi hsc => by
    obtain ⟨x, hx, hin⟩ := hheld hq hb' i hi
    have hxl := (how x hx).2.1
    obtain ⟨t, ht, he⟩ := Coll.off_of_inRange (hrtσ.2.1.1.2.2 x hxl).2.1 hin
    exact live_off_stack hpre hnf hxl ht (he ▸ hsc)
  have hnwq := hA.wf.noWrap q bq nq hq
  have hnws := hA.wf.noWrap q' bs ns hq'
  have hdstN : ∀ i < n, bq + BitVec.ofNat 64 od + BitVec.ofNat 64 i = bq + BitVec.ofNat 64 (od + i) :=
    fun i _ => Repr.addr_add _ _ _
  have hsrcN : ∀ i < n, bs + BitVec.ofNat 64 os + BitVec.ofNat 64 i = bs + BitVec.ofNat 64 (os + i) :=
    fun i _ => Repr.addr_add _ _ _
  -- the precondition
  have hmp : MemmovePre Sc st1.data := by
    refine ⟨(rtPre_call hpre hSc hrtσ hk1 hrsp1).1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hn, hdst]
      intro i hi
      rw [hdstN i hi]
      exact hk01 _ (hA.wf.mapped q bq nq hq (od + i) (by omega))
    · rw [hn, hsrc]
      intro i hi
      rw [hsrcN i hi]
      exact hk01 _ (hA.wf.mapped q' bs ns hq' (os + i) (by omega))
    · rw [hn, hdst]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hn, hsrc]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hn, hdst]
      have hr1 : (rspOf st1.data).toNat = (rspOf r.m0).toNat - fsz := by
        rw [hrsp1, toNat_sub_ofNat (by omega)]
      refine Coll.apart_of_bytes (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by show (rspOf st1.data).toNat + 8 ≤ 2 ^ 64; omega) hn0 (by decide) fun i hi hin => ?_
      rw [hdstN i hi] at hin
      rw [inRange_iff (by show (rspOf st1.data).toNat + 8 ≤ 2 ^ 64; omega), hr1] at hin
      exact hoff hq11 hq (od + i) (by omega) (frame_stack hpre hS (by omega) (by omega))
  have hrule : DataRule rt (CopyMem Sc st1.data) st1.data := by
    refine .of_rt (by call_rule hdfσ) (rtPre_call hpre hSc hrtσ hk1 hrsp1) fun a ha ho => ?_
    rw [hn, hdst] at ha
    obtain ⟨i, hi, rfl⟩ : ∃ i < n, a = bq + BitVec.ofNat 64 od + BitVec.ofNat 64 i := ⟨_, ha, by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
    rw [hdstN i hi] at ho
    obtain ⟨x, hx, hin⟩ := hheld hq11 hq (od + i) (by omega)
    have hxl := (how x hx).2.1
    obtain ⟨t, ht, he⟩ := Coll.off_of_inRange (hrtσ.2.1.1.2.2 x hxl).2.1 hin
    exact hrtσ.2.1.1.1 x hxl t ht (he ▸ ho)
  refine At2.call hA hm hpc hspec (hpc' hmp hrule) rfl (σ := σc) (res := []) (resM := []) (p := p)
    (lim := lim) (clim := [(q, od, od + n)]) (cp := []) (Rc := scratch st1.data Sc) hok ?_
  rintro st2 ⟨⟨⟨d, ⟨-, hby, hso, hsv⟩, hsc2⟩, hk2⟩, hdf2⟩
  let env := A.envAt r.k g st.data
  rw [hn, hdst, hsrc] at hby
  rw [hn, hdst] at hso
  -- memory after the call
  have hscr : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
    (Err.scratch_sub' hpre hSc hrsp1 h).1
  have hout : ∀ a, ¬scratch st1.data Sc a → ¬InRange (bq + BitVec.ofNat 64 od) n a →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 =>
    (hsc2 a h1).trans (hso a h2)
  have hso2 : SameOutside st1.data.dmem st2.data.dmem
      (fun a ↦ scratchRet r.m0 S a ∨ InRange (bq + BitVec.ofNat 64 od) n a) := fun a ha =>
    hout a (fun h => ha (.inl (hscr a h))) (fun h => ha (.inr h))
  have hbytes : ∀ i < n, st2.data.dmem.get? (bq + BitVec.ofNat 64 (od + i)) =
      st1.data.dmem.get? (bs + BitVec.ofNat 64 (os + i)) := by
    intro i hi
    have hns : ¬scratch st1.data Sc (bq + BitVec.ofNat 64 (od + i)) := fun h =>
      hoff hq11 hq (od + i) (by omega) (hscr _ h)
    have h1 := hby i (by simp [NativeRustcX64.bytesOf]; omega)
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at h1
    rw [hsc2 _ hns, ← hdstN i hi]
    refine h1.trans ?_
    rw [hsrcN i hi]
    have hmap : (st1.data.dmem.get? (bs + BitVec.ofNat 64 (os + i))).isSome :=
      hk01 _ (hA.wf.mapped q' bs ns hq' (os + i) (by omega))
    revert hmap
    cases st1.data.dmem.get? (bs + BitVec.ofNat 64 (os + i)) with
    | none => intro h; simp at h
    | some x => intro _; rfl
  -- the function's blocks
  have hRW : ∀ a, (scratchRet r.m0 S a ∨ InRange (bq + BitVec.ofNat 64 od) n a) →
      scratchRet r.m0 S a ∨ InRegions ex a := by
    intro a h
    refine h.imp id fun h => ?_
    obtain ⟨i, hi, rfl⟩ := Coll.off_of_inRange (by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) h
    rw [hdstN i hi]
    exact hext q bq nq hq11 hq (od + i) (by omega)
  have hrt2 := Coll.RtIn.write hpre hrt1 hso2 hk2 (by rw [hdf2, hdfσ]) fun a h =>
    (hRW a h).imp id fun ⟨x, hx, hin⟩ => ⟨x, List.mem_append_right _ hx, hin⟩
  have hso3 : SameOutside st.data.dmem st2.data.dmem (fun a ↦ InLim (A.envAt r.k g st.data) lim a ∨
      scratchRet r.m0 S a ∨ InRange (bq + BitVec.ofNat 64 od) n a) := fun a ha =>
    (hso2 a fun h => ha (.inr h)).trans (hs1 a fun h => ha (.inl h))
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st2.data.dmem := by
    intro b hb' t ht
    refine agree_other hpre hrt (W := ex) (fun x hx => List.mem_append_right _ hx) hso3
      (fun a h => h.elim (hlimS a) (hRW a)) (b := b)
      (List.mem_append_left _ hb') (fun hbW => ?_) b (List.mem_singleton_self _) t ht
    exact (List.nodup_append.mp hnd).2.2 b hb' b hbW rfl
  refine ⟨?_, nofun, fresh2_none hp, by rw [hal]; nofun, by rw [hbd]; nofun, fun a h => ?_,
    hP st2.data (blkG_of hb hagB hrt2) hso2 hbytes⟩
  · refine CallEff.mk (fun a ha => ?_) (fun a h => ?_) (fun q2 b m hq2 i hi h => ?_) (Kept.toRel hk2)
      (fun r' hr' => ?_)
    · refine hout a (fun h => ha (.inr (.inl h))) fun h => ha (.inl ?_)
      obtain ⟨i, hi, rfl⟩ := Coll.off_of_inRange (by
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) h
      refine ⟨(q, od, od + n), List.mem_singleton_self _, bq, nq, hq, ?_, ?_⟩ <;>
        simp only <;> rw [hdstN i hi, toNat_add_ofNat _ _ (by omega)] <;> omega
    · refine .inl (.inr ?_)
      obtain ⟨h1, h2⟩ := Err.scratch_sub' hpre hSc hrsp1 h
      unfold scratchRet at h1
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
      omega
    · rcases Nat.lt_or_ge q2 11 with hlt | hge
      · obtain ⟨-, -, -, hsc'⟩ := Err.base_byte hpre hS hA hrs hlab hlt hq2 hi
        exact hsc' (Err.scratch_sub' hpre hSc hrsp1 h)
      · exact hoff hge hq2 i hi (hscr _ h)
    · have := hsv.1 r' hr'
      exact this
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (gC_gok σc [] [] env st2.data) hcov (inLim_append.mpr (.inl h)))
        · rcases hlimR a h with h | h
          · exact .inl (covered_all (gC_gok σc [] [] env st2.data) hcov (inLim_append.mpr (.inr h)))
          · exact .inr (.inl (nb_bytes hrtA (by
              obtain ⟨x, hx, hin⟩ := h
              exact ⟨x, List.mem_append_right _ hx, hin⟩)))
      · obtain ⟨q2, hq2, b, sz, hbq, h1, h2⟩ := h
        rw [List.mem_singleton] at hq2
        subst hq2
        replace hbq : (A.regions g)[q]? = some (b, sz) := hbq
        rw [hq, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := bq) (a := a) (n := nq) (by omega) (by omega)
        exact .inr (.inl (nb_bytes hrtA (by
          obtain ⟨x, hx, hin⟩ := hheld hq11 hq i hi
          exact ⟨x, hx, hin⟩)))
    · exact .inr (.inl h)

end

end

#guard_axioms mem_call

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
