module

public import ProverAsm.Layout.X64.Build.Back.At2624
public import ProverAsm.Layout.X64.Build.FrozenStart
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec

/-!
# The execution at 2624, for its move and its drop (x86-64)

`At2624.release`: what the code from 2624 to 2658 needs of the state, read from the execution's 296 bytes where they
still are:
the frame, the source, its words, and the heap blocks that it owns, with the trace's. `At2624.release8`: the same from
the frozen
start (`BuildPre8`).
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp

set_option Elab.async false

public section

variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 m : MachineData}

/-- **What the execution's move and its drop need at 2624.** `remL a`: its pages, their `Vec`'s buffer, the
unconstrained reads'
buffer. The trace's blocks come after them. -/
theorem At2624.release (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : At2624 Q rt S σ0 T pool wp cell tb sc a m0 m) :
    ∃ σ, RtPre rt S σ m ∧ m.df = false ∧ (Mapped m.dmem (rspOf m) 2208 ∧ NoWrap (rspOf m) 2208) ∧
      (∀ q, InRange (rspOf m) 2208 q → ¬ σ.own q ∧ GotApart q 1) ∧
      -- the source
      ProverAsm.Runtime.WordAt m.dmem (rspOf m + 192#64) 8 (proveBuildLoc.exec m0).toNat ∧
      Mapped m.dmem (proveBuildLoc.exec m0) 296 ∧ NoWrap (proveBuildLoc.exec m0) 296 ∧
      Apart (rspOf m) 2208 (proveBuildLoc.exec m0) 296 ∧
      (∀ q, InRange (proveBuildLoc.exec m0) 296 q → ¬ scratchRet m S q ∧ ¬ σ.own q) ∧
      -- its words
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 0) a.pagesCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 8) a.pagesBuf.toNat ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 16) a.mem.pages.size ∧ a.mem.pages.size ≤ a.pagesCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 32) a.urCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 40) a.urBuf.toNat ∧
      (∀ j < a.mem.pages.size, UsizeAt m.dmem (off a.pagesBuf (8 * j)) (a.pages j).toNat) ∧
      ProverX64V3Clmul.Shim.Drop.Trace.CapOk m.dmem (off (proveBuildLoc.exec m0) 56) ∧
      -- its heap blocks
      (remL a ++ traceBlocks m.dmem (off (proveBuildLoc.exec m0) 56)).Nodup ∧
      ∀ x ∈ remL a ++ traceBlocks m.dmem (off (proveBuildLoc.exec m0) 56), x ∈ σ.live ∧
        ∀ q, InRange x.1 x.2 q → ¬ scratchRet m S q ∧ ¬ InRange (rspOf m) 2208 q := by
  obtain ⟨hrsp, hdf, he, hsame, -, fr, l, σ, hp, hrt, P, hrem⟩ := H
  obtain ⟨f1, f2, f3⟩ := rem_facts h hp
  have hfr : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hrE : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 := List.mem_cons_self
  have hrs : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
      1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hrE))
  have hE := execAt_mapped h.args.1
  have hnE : NoWrap (proveBuildLoc.exec m0) 296 := (h.entry (List.mem_append_left _ hrs)).1.1
  have stk : ∀ {q}, scratchRet m S q ↔ scratchRet m0 S q := fun {q} ↦ by unfold scratchRet; rw [hrsp]
  have fin : ∀ {q}, InRange (rspOf m) 2208 q → InRange (rspOf m0) 2888 q ∧ Fragment.InFrag m0 2888 q := fun {q} hq ↦ by
    rw [hrsp, Sym.inRange_iff (by omega)] at hq
    exact ⟨(frame_iff h).2 (by omega), h.frame.inFrag_iff.2 (by omega)⟩
  -- the words
  have wd : ∀ {o v : Nat}, o + 8 ≤ 296 → UsizeAt m0.dmem (off (proveBuildLoc.exec m0) o) v →
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) o) v := fun {o v} ho hv ↦ by
    refine ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦ ?_
    rw [off, add_ofNat_add]
    exact hsame _ (by omega)
  obtain ⟨⟨-, -, ⟨cap, c0, c8, c16, c4, -⟩, -, hpg⟩, e2, e32, e40, -, htr, -⟩ := h.args.1
  obtain ⟨-, -, hle, -⟩ := args_lt h
  -- the trace
  have tbs : ∀ {b}, b ∈ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) → _ := fun {b} hb ↦ end_tbs h hS8 f1 P hb
  obtain ⟨t1, t2⟩ := TraceAt.congr htr (d' := m.dmem) fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
      rw [off, add_ofNat_add]
      exact hsame _ (by omega)
    · exact ((tbs hb).2 q hq).1
  have hin : ∀ {x}, x ∈ remL a ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) → x ∈ σ.live ∧
      x ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
        traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) := fun {x} hx ↦ (List.mem_append.1 hx).elim
    (fun hx ↦ ⟨(hrem x hx).1, List.mem_append_left _ (List.mem_append_right _ (f2 x hx).1)⟩)
    fun hx ↦ ⟨(tbs hx).1, List.mem_append_right _ hx⟩
  have hpw := List.pairwise_append.1 h.front_pw
  refine ⟨σ, hrt, hdf, ⟨fun i hi ↦ (P.inFrag h hS8 (fin (inR _ hi)).2).2.2, by unfold NoWrap; rw [hrsp]; omega⟩,
    fun q hq ↦ ⟨(P.inFrag h hS8 (fin hq).2).1, (P.inFrag h hS8 (fin hq).2).2.1⟩, ?_,
        fun i hi ↦ by rw [hsame i hi]; exact hE i hi,
    hnE, ?_, fun q hq ↦ ⟨fun hs ↦ (arg_byte h hrs hq).2.1 (stk.1 hs), fun ho ↦ ?_⟩,
        by rw [off_zero]; rw [← off_zero (proveBuildLoc.exec m0)] at e2 ⊢; exact wd (by decide) e2,
    wd (by decide) c8, wd (by decide) c16, hle, wd (by decide) e32, wd (by decide) e40, fun j hj ↦ ?_,
    ProverX64V3Clmul.Shim.Drop.Trace.rowsOk_of t1, ?_, ?_⟩
  · have hm : Mapped m.dmem (rspOf m + 192#64) 8 := fun i hi ↦ by
      rw [show (192#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl, add_ofNat_add]
      exact (P.inFrag h hS8 (fin (inR _ (by omega))).2).2.2
    exact ⟨hm, he⟩
  · exact ProverX64V3Clmul.Trace.apart_of_not_inRange (Nat.succ_pos _) (Nat.succ_pos _) fun i hi hx ↦
      (arg_byte h hrs (inR _ hi)).2.2.2.2 (fin hx).1
  · obtain ⟨o1, -, -, o4, -⟩ := arg_byte h hrs hq
    rcases P.own q ho with ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩)
    · exact o1 h1
    · exact unm_none h1 (BarFix.mapped hE hq)
    · exact o4 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact (reads_off h hS8 hrE hq).1 ⟨b, f1 b hb, h1⟩
  · have hv := (hpg j hj).2.1
    have hm : (a.pagesBuf, 8 * a.pagesCap) ∈ remL a := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold vecL
      rw [ite_eq_right (by omega)]
      exact List.mem_singleton_self _
    refine ProverAsm.Bus.X64.UsizeAt.of_eq hv fun i hi ↦ (hrem _ hm).2.2 _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [t2]
    refine (List.Pairwise.imp_of_mem (R := fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (fun {x y} hx _ hxy e ↦ ?_)
      (List.pairwise_append.2 ⟨f3, hpw.2.1, fun x hx y hy ↦ hpw.2.2 x (List.mem_append_right _ (f2 x hx).1) y hy⟩))
    subst e
    have := (hrt.2.2.1.2.2 x (hin hx).1).2.2.2.2.1
    unfold Apart at hxy
    omega
  · rw [t2]
    exact fun x hx ↦ ⟨(hin hx).1, fun q hq ↦ ⟨fun hs ↦ (arg_byte h (hin hx).2 hq).2.1 (stk.1 hs), fun hf ↦
      (arg_byte h (hin hx).2 hq).2.2.2.2 (fin hf).1⟩⟩

/-- **`At2624.release` from the frozen start.** -/
theorem At2624.release8 (h : BuildPre8 rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (H : At2624 Q rt S σ0 T pool wp cell tb sc a m0 m) :
    ∃ σ, RtPre rt S σ m ∧ m.df = false ∧ (Mapped m.dmem (rspOf m) 2208 ∧ NoWrap (rspOf m) 2208) ∧
      (∀ q, InRange (rspOf m) 2208 q → ¬ σ.own q ∧ GotApart q 1) ∧
      -- the source
      ProverAsm.Runtime.WordAt m.dmem (rspOf m + 192#64) 8 (proveBuildLoc.exec m0).toNat ∧
      Mapped m.dmem (proveBuildLoc.exec m0) 296 ∧ NoWrap (proveBuildLoc.exec m0) 296 ∧
      Apart (rspOf m) 2208 (proveBuildLoc.exec m0) 296 ∧
      (∀ q, InRange (proveBuildLoc.exec m0) 296 q → ¬ scratchRet m S q ∧ ¬ σ.own q) ∧
      -- its words
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 0) a.pagesCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 8) a.pagesBuf.toNat ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 16) a.mem.pages.size ∧ a.mem.pages.size ≤ a.pagesCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 32) a.urCap ∧
      UsizeAt m.dmem (off (proveBuildLoc.exec m0) 40) a.urBuf.toNat ∧
      (∀ j < a.mem.pages.size, UsizeAt m.dmem (off a.pagesBuf (8 * j)) (a.pages j).toNat) ∧
      ProverX64V3Clmul.Shim.Drop.Trace.CapOk m.dmem (off (proveBuildLoc.exec m0) 56) ∧
      -- its heap blocks
      (remL a ++ traceBlocks m.dmem (off (proveBuildLoc.exec m0) 56)).Nodup ∧
      ∀ x ∈ remL a ++ traceBlocks m.dmem (off (proveBuildLoc.exec m0) 56), x ∈ σ.live ∧
        ∀ q, InRange x.1 x.2 q → ¬ scratchRet m S q ∧ ¬ InRange (rspOf m) 2208 q :=
  At2624.release h.toAt.1 hS8 H

end

#guard_axioms At2624.release8
#guard_axioms At2624.release

end ProverAsm.Layout.X64.Build.Back
