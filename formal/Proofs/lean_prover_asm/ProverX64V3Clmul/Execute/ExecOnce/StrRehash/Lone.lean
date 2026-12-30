module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Contract
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Spec
public import ProverAsm.Runtime.X64.TableLone

/-!
# The names' `reserve_rehash` outside a claim, x86v3clmul: the proof

`strRehash_spec`: `StrRehashSpec` on the C library's contracts, from the walk that serves a claim (`goRehash`) and `AllocGo.lone`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Hrk (inRange_off)
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0

@[expose] public section

/-- The keys' bytes that are data memory. -/
def KeyIn (N : BitVec 64 → Prop) (d : DataMem) (q : BitVec 64) : Prop := N q ∧ (d.get? q).isSome

end

public section

/-- An entry's key is data memory. -/
theorem strEntryIn_mapped {N : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {k : String} {v : Nat} (h : strEntryIn N d a k v) :
    strEntryIn (KeyIn N d) d a k v := by
  obtain ⟨⟨h1, h2⟩, p, h3, h4⟩ := h
  refine ⟨⟨h1, h2⟩, p, h3, fun i hi ↦ ⟨h4 i hi, ?_⟩⟩
  obtain ⟨p', h5, -, h6, -⟩ := h1
  obtain rfl : p' = p := BitVec.eq_of_toNat_eq (h5.2.symm.trans h3.2)
  have hl : i < k.toUTF8.toList.length := by rwa [name_len]
  rw [h6 i hl]
  rfl

theorem strEntryIn_sub {N N' : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {k : String} {v : Nat} (hN : ∀ q, N q → N' q)
    (h : strEntryIn N d a k v) : strEntryIn N' d a k v :=
  ⟨h.1, h.2.imp fun _ h ↦ ⟨h.1, fun i hi ↦ hN _ (h.2 i hi)⟩⟩

section
variable [Host] {rt : Runtime} {S k' k'' : Nat} {tb : BitVec 64} {N : BitVec 64 → Prop} {σ : RtState} {ctrl : BitVec 64} {t : Tab}
  {mp : String → Option Nat} {m : MachineData}

/-- **The names' `reserve_rehash` outside a claim.** -/
theorem strRehash_spec (hp : NativeRustcX64.Placed code k') (hpc' : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal.code k'')
    (L : LoneLib rt tb) (hS : rt.budget + 192 ≤ S) : StrRehashSpec rt S := by
  intro N σ ctrl t mp m h
  have h0 := h.lone (R := KeyIn N m.dmem) h.2.2.2.2.2.2.2.2.2.2.2.2.2 fun p hp ↦ ⟨hp.2, (h.2.2.2.2.2.2.2.2.2.1 p hp.1).1, (h.2.2.2.2.2.2.2.2.2.1 p hp.1).2.2.2⟩
  have hoff := fun p ↦ h.hdr_off (p := p)
  obtain ⟨hdf, -, h2, h3, -, -, h4, -, h6, h7, h8, h9, h10, -⟩ := h
  have hown : ∀ q, KeyIn N m.dmem q ∨ InRange (reg m .rdi) 32 q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q := fun q hq ↦
    ⟨(h0.use q hq).1, fun hs ↦ hq.elim (fun hq ↦ (h7 q hq.1).2.1 hs) fun hq ↦ hoff q hq hs⟩
  have he : Ent S (KeyIn N m.dmem) ctrl t mp (KeyIn N m.dmem) (InRange (reg m .rdi) 32) m :=
    { stack := h0.rt.1
      df := hdf
      got := h0.seen
      own := hown
      sep := fun q hq ↦ ⟨fun hk ↦ (h7 q hk.1).2.2.1 hq, fun l hl i hi hin ↦ h0.got l hl i hi (by rwa [BarFix.one hin])⟩
      held := h0.held
      tbl := ⟨h2.ptr, h2.mask, h2.growth, h2.items, h2.align, h2.ctrlBytes, fun i hi hf ↦ strEntryIn_mapped (h2.elems i hi hf)⟩
      rep := h3
      full := h8
      noDel := h9
      few := h10
      noWrap := h4.1 _ List.mem_cons_self
      wr := fun _ h ↦ h
      names := fun _ h ↦ h }
  refine (AllocGo.lone L h0 _ _ σ ⟨m, _⟩ h0.start (goRehash (stop := AtAllocFailure) hp hpc' hS (fun _ h ↦ h.1) he)).monoR fun st' h' ↦ h'.symm.imp_left ?_
  rintro ⟨σ', bs, hl, h1, h2, h3, ⟨hd, ctrl', t', rfl, a2, a3, a4, a5, -, -⟩, hr⟩
  exact ⟨h1, h2, hd, hl.body.hole, σ', ctrl', t', hl.post h0 hr h3, hl.body.own,
    ⟨a2.ptr, a2.mask, a2.growth, a2.items, a2.align, a2.ctrlBytes, fun i hi hf ↦ strEntryIn_sub (fun _ h ↦ h.1) (a2.elems i hi hf)⟩,
    a3, a4, a5, hl.live, .inr fun b hb ↦ hl.handed h0 hb⟩

#guard_axioms strRehash_spec

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
