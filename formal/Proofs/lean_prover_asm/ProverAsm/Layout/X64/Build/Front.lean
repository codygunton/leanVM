module

public import ProverAsm.Layout.X64.Build.D1Inline
public import ProverAsm.Layout.X64.Build.D1Pub
public import ProverAsm.Layout.X64.Build.D1End
public import ProverAsm.Layout.X64.Build.Move

/-!
# The build's first part: what `g_powers`' dispatch leaves to the cuts (x86-64)

`keep_dispatch`: a dispatch changes no byte of the cuts' regions but the slot of `drain`'s return address.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Pool.GPowers (gWord)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open D1

@[expose] public section

end

public section

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S Sr : Nat} {σ0 σ' σ1 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {g : Nat → BitVec 64} {st o e : MachineState} {t : BitVec 64} {lines1 : Nat →
      BitVec 64 × Nat}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- What a byte of the cuts' regions is: of the frame, of the run's data and `IN_TASK`, of a GOT slot, of a static, or
read-only. -/
theorem kept_cases {q : BitVec 64} (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) :
    Fragment.InFrag m0 2888 q ∨ (∃ r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)],
        InRange r.1 r.2 q) ∨
      (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) ∨
      (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange
          (addrOf globalPanicCountLabel) 8 q) ∨
      ∃ r ∈ ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf
          inTaskTlsIndexLabel] ++ buildRod,
        InRange r.1 r.2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.1 hr with hr | hr
  swap
  · exact .inr (.inr (.inr (.inr (mem_back (lcpi_back hr hin)))))
  simp only [buildRegions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (((((rfl | rfl | rfl) | (rfl | rfl)) | ⟨l, hl, rfl⟩) | ⟨x, hx, rfl⟩) | rfl)
  · exact .inl hin
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)
  · exact .inr (.inr (.inl ⟨"malloc", by simp [runtimeSyms], hin⟩))
  · exact .inr (.inl ⟨_, List.mem_append_right _ List.mem_cons_self, hin⟩)
  · exact .inr (.inr (.inl ⟨l, (by decide : ∀ l ∈ gotS1, l ∈ runtimeSyms) l hl, hin⟩))
  · exact (lab_in hx hin).elim (fun hs ↦ .inr (.inr (.inr (.inl hs)))) fun hb ↦ .inr (.inr (.inr (.inr (mem_back hb))))
  · exact .inr (.inl ⟨_, by simp [buildReads], hin⟩)

/-- **A dispatch does not write in the cuts' regions**, but for the stack below the frame. -/
theorem keep_dispatch (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q)
        (hs : ¬ scratch m0 S q) : ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  obtain ⟨h1, h2, -⟩ := keep_off h hS8 hq
  have hlo := keep_loose h hS8 hq
  have hc := kept_cases hq
  -- a region that `FragmentFrame` lists holds no byte of the pool and of its threads
  have rsP : ∀ {r : BitVec 64 × Nat}, r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
      1)] → InRange r.1 r.2 q →
      ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun {r} hr hin hb ↦ (h.frame.sharedApart.2.2.2.1 q hb).2.2.2
    ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append] at hr ⊢
      exact hr.elim (fun hr ↦ .inl (.inl (.inl (.inr hr)))) fun hr ↦ .inl (.inl (.inl (.inl (.inr hr)))))), hin⟩
  have got : ∀ {l}, l ∈ runtimeSyms → InRange (gotAddr l) 8 q → GotApart q 1 → False := fun {l} hl hin hg ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact hg l hl j hj (BarFix.self _)
  have np : ¬ ((PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q)) := fun hp ↦ by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := hp.elim (fun hp ↦ .inl
        (.inl hp)) fun hp ↦ lateMem_bytes hp.1 hp.2
    have hx := pool_byte h hb
    rcases hc with hc | ⟨r, hr, hc⟩ | ⟨l, hl, hc⟩ | hc | ⟨r, hr, hc⟩
    · exact hx.2.2.1 hc
    · exact rsP hr hc hb
    · exact got hl hc hx.2.2.2.2.1
    · rcases hp with hp | ⟨hT, hp⟩
      · exact h.frame.sharedApart.1 q hp (hc.imp_right fun hc ↦ hc.imp_right .inr)
      · obtain rfl := h.2.2.2.2.1.two hT
        have hy := h.2.2.2.2.1.2.2.1 hT q hp
        rcases hc with hc | hc | hc
        · exact hy.2.2.1 (.inl hc)
        · exact hy.2.2.1 (.inr (.inl hc))
        · exact hy.2.2.2 hc
    · exact (back_byte h hS8 hr hc).2 hb
  rintro (hq | hq | hq | hq | ⟨i, hi, hq | hq⟩ | hq | hq)
  · exact hs hq
  · exact h1 hq
  · exact unm_none hq h2
  · exact np hq
  · have hr : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
    rcases hc with hc | ⟨r, hm, hc⟩ | ⟨l, hl, hc⟩ | hc | ⟨r, hm, hc⟩
    · exact (h.frame.byte hc).2 hr
    · exact h.scratchPre q hr ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), hc⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_eq hc
      exact (h.2.2.2.2.1.cellsGot i hi).1 l hl j hj hq
    · exact (pool_byte h (.inl (.inr (hc.imp_right fun hc ↦ hc.imp_right .inr)))).2.2.2.2.2.1 hr
    · exact back_scratch h hm hc hr
  · exact hlo (.inl (.inr (.inr ⟨i, hi, hq⟩)))
  · exact h1 hq
  · exact unm_none hq h2

section
variable (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
  (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ' st.data) (R : PubEnd k pool (rspOf m0)
      (g 22) t st.data.dmem o)
  (D : AtDone k rt S σ0 T pool wp cell sc a m0 σ' (g 22) (nOf g) o e σ1 lines1)
include h hT hr R D

include hS8

end

end

end

end ProverAsm.Layout.X64.Build
