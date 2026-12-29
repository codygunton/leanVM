module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# A dispatch of the build, whatever its job (x86-64)

- `JobAt`: what a job must say at a site of the build; `SiteEnd`: the state at the site's end, a point along the build
(`PastL`).
- `site_run`: **a whole site**, from the generic `Runtime.X64.DispSite.site_run`.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

end

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l l' : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}

/-- `PastL` reads the lines of the `T` workers only. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.congr_lines (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (he : ∀ i < T,
        l' i = l i) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr Ex σ d := by
  refine .of_parts h P.sub P.tab P.rt.1 P.live P.own (fun i hi q hq ↦ P.lines i hi q (by rwa [he i hi] at hq)) P.new
      P.threads P.hole P.kept
    (fun hT ↦ ?_) (fun i hi ↦ ?_) P.idle (fun q hq hm ↦ P.same q ?_) P.same
  · have L := P.since hT
    exact ⟨L.kept, L.own, fun i hi q hq ↦ L.lines i hi q (by rwa [he i hi] at hq), L.threads, L.workers, L.started⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.tls i hi
    rw [he i hi]
    refine ⟨t1, t2, fun j hj hne ↦ ?_, t4, t5, t6, t7⟩
    rw [he j hj]
    exact t3 j hj hne
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hf := pool_firm h hb hm
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)

end

section
variable [Host] {C : SiteC} {k : Nat} {rt₀ rt : Runtime} {S Sd : Nat} {σ0 σ σ1 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {l l1 : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)}
      {Ex : BitVec 64 → Prop} {s : MachineData}
  {st : MachineState} {q : BitVec 64}

/-- The live blocks of the start but its lines and the blocks of `a.taken` are live. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.liveT {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr
    Ex σ s) :
    ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ.live := fun b hb h1 h2 ↦
  P.live b hb (fun hx ↦ by
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
    exact h1 i (List.mem_range.1 hi) he.symm) fun hx ↦ h2 (P.sub b hx)

end

end

end ProverAsm.Layout.X64.Build.Disp
