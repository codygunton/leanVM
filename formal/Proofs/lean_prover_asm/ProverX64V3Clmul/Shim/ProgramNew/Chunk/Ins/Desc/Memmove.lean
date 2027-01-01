module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc

/-!
# A call of `memmove` within a block of the blocks loop

`memmove_call`: at a leaf of a walk from a cut `A` of the blocks loop, the function holding the
extra blocks `ex` (`BlkG`), a call of `memmove(x + o1, x + o2, n)` (`MemmoveSpec`) within a block
`x` of `ex` returns to the cut `B`. After it, the `n` bytes at `x + o1` are those that were at
`x + o2`, the other blocks of `ex` are as they were, and so are `x`'s bytes outside the destination.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A call of `memmove(x + o1, x + o2, n)` from the blocks loop**, `x` a block of the extra
blocks `ex`: from cut `A` (the base regions, then regions inside `ex`), the call at a walk's leaf
returns to `B` (no new region); the `n` bytes at `x + o1` hold those that were at `x + o2`; the
other blocks of `ex` and `x`'s bytes outside the destination are kept. -/
theorem memmove_call (hr : r.Ok rt S) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    (hmm : MemmoveSpec rt Sc) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hb : BlkG rt r cj ex g st.data) (hrs : A.rs.take 11 = baseRs)
    (hlab : A.labels = labsIdx)
    (hext : ∀ q b m, 11 ≤ q → (A.regions g)[q]? = some (b, m) → ∀ i < m,
      InRegions ex (b + BitVec.ofNat 64 i))
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt r.k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt r.k g st.data) r.k st1 (.call "memmove" B.i)) {x : HeapBlock}
    (hx : x ∈ ex) {o1 o2 n : Nat} (hn : 0 < n) (h1 : o1 + n ≤ x.2) (h2 : o2 + n ≤ x.2)
    (hrdi : reg st1.data .rdi = x.1 + BitVec.ofNat 64 o1)
    (hrsi : reg st1.data .rsi = x.1 + BitVec.ofNat 64 o2) (hrdx : (reg st1.data .rdx).toNat = n)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    {clim : List (Nat × Nat × Nat)} {p : Nat} {σc : List (Nat × Sym)}
    (hok : callOk2 σc [] [] A B p Sy [(0, 0, fsz)] clim [] = true)
    (hclim : ∀ t < n, InLim (A.envAt r.k g st.data) clim (x.1 + BitVec.ofNat 64 (o1 + t)))
    (hclimB : ∀ a, InLim (A.envAt r.k g st.data) clim a → InRegions ex a)
    (hcov : (A.dirty ++ [(0, 0, fsz)]).all (covered σc [] A B) = true)
    (hp : B.rs.length ≤ p) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hP : ∀ d2 : MachineData, BlkG rt r cj ex g d2 →
      (∀ t < n, d2.dmem.get? (x.1 + BitVec.ofNat 64 (o1 + t)) =
        st.data.dmem.get? (x.1 + BitVec.ofNat 64 (o2 + t))) →
      (∀ y ∈ ex, y ≠ x → ∀ t < y.2,
        d2.dmem.get? (y.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (y.1 + BitVec.ofNat 64 t)) →
      (∀ t < x.2, ¬(o1 ≤ t ∧ t < o1 + n) →
        d2.dmem.get? (x.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (x.1 + BitVec.ofNat 64 t)) →
      P' (gC σc [] [] (A.envAt r.k g st.data) d2) d2) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ r.At S B P' (gC σc [] [] (A.envAt r.k g st.data) st2.data) st2) st1 := by
  obtain ⟨hpl, hpre⟩ := hr
  have hc0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  obtain ⟨hs1, hk01, hdf1⟩ := Chunk.leaf_mem ⟨hpl, hpre⟩ hS hA hc0 hm (.inl rfl) hw
  have hk1 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hag1 := Coll.RtIn.agree hpre hrt hs1 fun _ h => h
  have hrt1 := Coll.RtIn.stack hpre hrt hs1 hk01 hdf1 fun _ h => h
  obtain ⟨σ, hrtA⟩ := rtIn_iff.mp hrt1
  have hrtA0 := hrtA
  obtain ⟨hdfσ, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrtA0
  have hrsp1 := Err.rsp_call hA hc0 hm hrsp
  have hsc : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
    (Err.scratch_sub' hpre hSc hrsp1 h).1
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  -- the block
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ ex with hnb
  have hxN : x ∈ nb := List.mem_append_right _ hx
  have hxl := (how x hxN).2.1
  obtain ⟨hxM, hxW, -, -, -, hxlt⟩ := hrtσ.2.1.1.2.2 x hxl
  have hxlt' : x.1.toNat + x.2 < 2 ^ 64 := hxlt
  have ho1 : (x.1 + BitVec.ofNat 64 o1).toNat = x.1.toNat + o1 := toNat_add_ofNat _ _ (by omega)
  have hnw1 : NoWrap (x.1 + BitVec.ofNat 64 o1) n := by unfold NoWrap; rw [ho1]; omega
  have ho2 : (x.1 + BitVec.ofNat 64 o2).toNat = x.1.toNat + o2 := toNat_add_ofNat _ _ (by omega)
  have hnw2 : NoWrap (x.1 + BitVec.ofNat 64 o2) n := by unfold NoWrap; rw [ho2]; omega
  -- a byte of a held block is off the stack
  have hoff : ∀ y ∈ nb, ∀ t < y.2, ¬scratchRet r.m0 S (y.1 + BitVec.ofNat 64 t) := fun y hy t ht =>
    live_off_stack hpre hnf (how y hy).2.1 ht
  -- the destination's bytes: the block's
  have hdstB : ∀ a, InRange (x.1 + BitVec.ofNat 64 o1) n a → ∃ t < x.2, a = x.1 + BitVec.ofNat 64 t := by
    intro a h
    obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hnw1 h
    exact ⟨o1 + t, by omega, Repr.addr_add _ _ _⟩
  -- the precondition
  have hrtpre := rtPre_call hpre hSc hrtσ hk1 hrsp1
  have hrspN : (rspOf st1.data).toNat = (rspOf r.m0).toNat - fsz := by
    rw [hrsp1, toNat_sub_ofNat (by omega)]
  have hPc : MemmovePre Sc st1.data ∧ DataRule rt (CopyMem Sc st1.data) st1.data := by
    refine ⟨?_, .of_rt (by call_rule hdfσ) hrtpre fun q hq ho => by
      rw [hrdi, hrdx] at hq
      obtain ⟨t, ht, rfl⟩ := hdstB q hq
      exact hrtσ.2.1.1.1 x hxl t ht ho⟩
    unfold MemmovePre
    simp only [hrdi, hrsi, hrdx]
    refine ⟨hrtpre.1, fun t ht => ?_, fun t ht => ?_, hnw1, hnw2, ?_⟩
    · rw [Repr.addr_add]
      exact hxM _ (by omega)
    · rw [Repr.addr_add]
      exact hxM _ (by omega)
    · have hrs8 : (rspOf st1.data).toNat + 8 ≤ 2 ^ 64 := hrtpre.1.2.1
      by_contra hc
      unfold Apart at hc
      have hlo : (rspOf st1.data).toNat < x.1.toNat + o1 + n := by rw [ho1] at hc; omega
      have hhi : x.1.toNat + o1 < (rspOf st1.data).toNat + 8 := by rw [ho1] at hc; omega
      -- a common byte: on the stack and in the block
      let t := if x.1.toNat + o1 ≤ (rspOf st1.data).toNat then (rspOf st1.data).toNat - x.1.toNat
        else o1
      have ht1 : o1 ≤ t ∧ t < o1 + n ∧ (rspOf st1.data).toNat ≤ x.1.toNat + t ∧
          x.1.toNat + t < (rspOf st1.data).toNat + 8 := by
        simp only [t]; split <;> omega
      have hxt : (x.1 + BitVec.ofNat 64 t).toNat = x.1.toNat + t := toNat_add_ofNat _ _ (by omega)
      refine hoff x hxN t (by omega) ?_
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, hxt]
      constructor <;> omega
  -- the call's footprint: the scratch stack
  let Rc : BitVec 64 → Prop := fun a ↦ scratch st1.data Sc a
  refine At2.call hA hm hpc hmm hPc rfl (σ := σc) (res := []) (resM := []) (p := p)
    (lim := [(0, 0, fsz)]) (clim := clim) (cp := []) (Rc := Rc) hok ?_
  rintro st2 ⟨⟨⟨dd, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa hsv
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  let env := A.envAt r.k g st.data
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a ↦ Rc a ∨ InRange (x.1 + BitVec.ofNat 64 o1) n a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  -- a byte of a held block: off the scratch stack
  have hnsc : ∀ y ∈ nb, ∀ t < y.2, ¬Rc (y.1 + BitVec.ofNat 64 t) := fun y hy t ht h =>
    hoff y hy t ht (hsc _ h)
  -- the held blocks' bytes outside the destination are kept
  have hkeep : ∀ y ∈ nb, ∀ t < y.2, ¬InRange (x.1 + BitVec.ofNat 64 o1) n (y.1 + BitVec.ofNat 64 t) →
      st2.data.dmem.get? (y.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (y.1 + BitVec.ofNat 64 t) :=
    fun y hy t ht hd => (hfr _ fun h => h.elim (hnsc y hy t ht) hd).trans (hag1 y hy t ht)
  -- the destination: the source's bytes
  have hdst : ∀ t < n, st2.data.dmem.get? (x.1 + BitVec.ofNat 64 (o1 + t)) =
      st.data.dmem.get? (x.1 + BitVec.ofNat 64 (o2 + t)) := by
    intro t ht
    have hs2 : st2.data.dmem.get? (x.1 + BitVec.ofNat 64 (o1 + t)) =
        dd.get? (x.1 + BitVec.ofNat 64 (o1 + t)) := hsd _ (hnsc x hxN (o1 + t) (by omega))
    have hb := hby t (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact ht)
    rw [Repr.addr_add] at hb
    rw [hs2, hb]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [Repr.addr_add, ← hag1 x hxN (o2 + t) (by omega)]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hxM (o2 + t) (by omega))
    rw [hv]
    rfl
  -- the runtime and the blocks loop's facts
  have hRw : ∀ a, (Rc a ∨ InRange (x.1 + BitVec.ofNat 64 o1) n a) →
      scratchRet r.m0 S a ∨ InRegions nb a := by
    intro a h
    rcases h with h | h
    · exact .inl (hsc a h)
    · obtain ⟨t, ht, rfl⟩ := hdstB a h
      exact .inr ⟨x, hxN, ProverAsm.Bus.X64.BTree.inRange_off ht (by omega)⟩
  have hrt2 := Coll.RtIn.write hpre hrt1 hfr hkept (hdf2.trans hdfσ.symm) hRw
  -- another held block: apart from `x`, so off the destination
  have hap : ∀ y ∈ nb, y ≠ x → ∀ t < y.2,
      ¬InRange (x.1 + BitVec.ofNat 64 o1) n (y.1 + BitVec.ofNat 64 t) := by
    intro y hy hne t ht hin
    obtain ⟨u, hu, he⟩ := hdstB _ hin
    have hyl := (how y hy).2.1
    obtain ⟨-, hyW, -⟩ := hrtσ.2.1.1.2.2 y hyl
    exact not_inRange_of_apart hyW hxW
      (ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 hyl hxl hne) ht
      (by rw [he]; exact ProverAsm.Bus.X64.BTree.inRange_off hu (by omega))
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj) st.data.dmem
      st2.data.dmem := fun y hy t ht =>
    hkeep y (List.mem_append_left _ hy) t ht (hap y (List.mem_append_left _ hy)
      (fun he' => (List.nodup_append.mp hnd).2.2 y hy x hx he') t ht)
  -- `x`'s bytes outside the destination
  have hxkeep : ∀ t < x.2, ¬(o1 ≤ t ∧ t < o1 + n) →
      st2.data.dmem.get? (x.1 + BitVec.ofNat 64 t) = st.data.dmem.get? (x.1 + BitVec.ofNat 64 t) := by
    intro t ht hno
    refine hkeep x hxN t ht fun hin => hno ?_
    have hxt : (x.1 + BitVec.ofNat 64 t).toNat = x.1.toNat + t := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [ho1]; omega), ho1, hxt] at hin
    omega
  have hb2 : BlkG rt r cj ex g st2.data := blkG_of hb hagB hrt2
  have scratchOut : ∀ a, scratch st1.data Sc a → Out r.σ0 S r.m0 a ∨ Unm r.m0 a := by
    intro a h
    refine .inl (.inr ?_)
    obtain ⟨h1, h2⟩ := Err.scratch_sub' hpre hSc hrsp1 h
    unfold scratchRet at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h1
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  refine ⟨⟨hfr.mono fun a h => h.elim (fun h => .inr (.inl h))
      fun h => .inl (by
        obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hnw1 h; rw [Repr.addr_add]; exact hclim t ht),
      fun a h => scratchOut a h, fun q b m hq i hi h => ?_, Kept.toRel hkept, hsv.1⟩,
    nofun, fresh2_none hp, by rw [hal]; nofun, by rw [hbd]; nofun, fun a h => ?_,
    hP st2.data hb2 hdst (fun y hy hne t ht => hkeep y (List.mem_append_right _ hy) t ht
      (hap y (List.mem_append_right _ hy) hne t ht)) hxkeep⟩
  · -- a region's byte: off the scratch stack
    rcases Nat.lt_or_ge q 11 with hlt | hge
    · obtain ⟨-, -, -, hsc'⟩ := Err.base_byte hpre hS hA hrs hlab hlt hq hi
      exact hsc' (Err.scratch_sub' hpre hSc hrsp1 h)
    · obtain ⟨y, hy, hin⟩ := hext q b m hge hq i hi
      have hyN : y ∈ nb := List.mem_append_right _ hy
      obtain ⟨t, ht, he⟩ := Coll.off_of_inRange (hrtσ.2.1.1.2.2 y (how y hyN).2.1).2.1 hin
      rw [he] at h
      exact hnsc y hyN t ht h
  · rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (gC_gok σc [] [] env st2.data) hcov h)
      · obtain ⟨y, hy, hin⟩ := hclimB a h
        have hyN : y ∈ nb := List.mem_append_right _ hy
        obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hrtσ.2.1.1.2.2 y (how y hyN).2.1).2.1 hin
        exact .inr (.inl ((how y hyN).2.2 t ht))
    · exact .inr (.inl h)

end

end

#guard_axioms memmove_call

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
