module

public import ProverAsm.Contract.Prove.IntoProofSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.PsSteps
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Runtime.FragmentCall
import ProverAsm.Heavy

/-!
# The call of `into_proof` at the end of `prove_execution` meets its contract

**`into_spec`**: from 6489, the call (6491) meets `into_proof`'s precondition and returns (6492) as `IntoPost`, or stops
in the allocator, given `into_proof`'s contract.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.IntoProofSite
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The callee-saved registers but RSP: ghosts 20 to 25. -/
def saved : List (Reg64 × Sym) :=
  [(.rbp, .var 20), (.rbx, .var 21), (.r12, .var 22), (.r13, .var 23), (.r14, .var 24), (.r15, .var 25)]

/-- **Before the call.** Region 0 is the return slot and the frame. -/
def cI : Cut2 where
  i := 6489
  rs := [(17, 2896)]
  regs := (.rsp, .ptr 0 8) :: saved
  words := []
  ret := 6492

/-- The ghosts: 17 the region's base, 20 to 25 the callee-saved registers. -/
def startI (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if j = 20 then reg m .rbp else if j = 21 then reg m .rbx else
    if j = 22 then reg m .r12 else if j = 23 then reg m .r13 else if j = 24 then reg m .r14 else reg m .r15

sym_walk wI := run code [] [6492] cI.i cI.S

theorem wI_ok : writesWithin wI.S0 [(0, 0, 8)] = true ∧ wI.S0.reg .rdi = some (.ptr 0 1352) ∧
    wI.S0.reg .rsi = some (.var 21) ∧ wI.S0.reg .rsp = some (.ptr 0 0) ∧ ∀ q ∈ saved, wI.S0.reg q.1 = some q.2 := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S S' : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {m : MachineData}

/-- **`into_proof` at its call** (6489 to 6492). -/
theorem into_spec (hp : Placed code k) (hI : IntoProofSpec rt S') (hS' : intoProofStack S' + 8 ≤ S)
    (h1 : IntoPre rt S σ sponge proof openings h m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 6492) ∧
      IntoPost rt S S' σ sponge proof openings h m st.data) ∨ AtStop st) ⟨m, Host.addrOf (k + 6489)⟩ := by
  have hSN := h1.rtPre.1.1
  have n3 := Fragment.sub_toNat hSN
  have hlt := (rspOf m).isLt
  have hap := List.pairwise_cons.mp h1.apart.2
  have hbig : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 2888) := h1.apart.1 _ List.mem_cons_self
  have n2 : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := by
    unfold NoWrap at hbig
    rw [n3, sum_stk hSN] at hbig
    exact hbig
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hN : ∀ o, o < 2888 → (frameAt m o).toNat = (rspOf m).toNat + o := fun o ho => toNat_add_ofNat _ _ (by omega)
  have hbase : reg m .rbx = frameAt m 480 := h1.slot
  -- the walk
  obtain ⟨g, hge⟩ : ∃ g, g = startI m := ⟨_, rfl⟩
  have hreg : (cI.envAt k g m).regions = [(Fragment.fragBase m, 2896)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cI.envAt k g m) = startI m j := by rw [hge]; exact fun _ => rfl
  have h0 : (cI.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2896) := by rw [hreg]; rfl
  have hb0 : (cI.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hsv : ∀ q ∈ saved, q.2.eval (cI.envAt k g m) = reg m q.1 := fun q hq => by
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hv _
  have hsome : ∀ i < 2896, (m.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 i)).isSome := fun i hi => by
    by_cases h8 : 8 ≤ i
    · rw [Init.frag_at m h8]
      exact h1.frame _ (by omega)
    · have h2 := h1.rtPre.1.2.2 (S - 8 + i) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + i) = Fragment.fragBase m + BitVec.ofNat 64 i from
        BitVec.eq_of_toNat_eq (by
          rw [toNat_add_ofNat _ _ (by rw [n3]; omega), n3, toNat_add_ofNat _ _ (by omega), hfb]
          omega)] at h2
  have hwf : (cI.envAt k g m).WFRo := by
    refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;>
      rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; omega
    · match r, hr' with
      | 0, hr' => cases hr'; exact fun i hi => hsome i hi
    · rw [hreg] at hr''
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hmatch : Match (cI.envAt k g m) cI.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun q hq => by simp [cI] at hq) (fun q hq => by simp [cI] at hq)
      (fun q hq => by simp [cI] at hq) (fun q hq => by simp [cI] at hq) (fun q hq => by simp [cI] at hq)
    rcases List.mem_cons.mp hq with rfl | hq
    · show rspOf m = (cI.envAt k g m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · exact (hsv q hq).symm
  refine walk_then hp wI hwf ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 6489)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wI_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (InRange (Fragment.fragBase m) 8) :=
    (hm.sameOutside_within hwf l1).mono fun a ⟨q, hq, b, sz, hb, h3, h4⟩ => by
      obtain rfl := List.mem_singleton.mp hq
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      simp only at h3 h4
      rw [inRange_iff (by omega)]
      omega
  have hk1 : Kept m.dmem st1.data.dmem := hm.kept_ro hwf
  have hrdi : reg st1.data .rdi = frameAt m 1344 := by
    refine (hm.regs _ _ l2).trans ?_
    show (cI.envAt k g m).base 0 + BitVec.ofInt 64 ((1352 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
    exact Init.frag_at m (by decide)
  have hrsi : reg st1.data .rsi = frameAt m 480 := ((hm.regs _ _ l3).trans (hv 21)).trans hbase
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ l4).trans ?_
    show (cI.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  -- the regions of the call
  have h480 := hN 480 (by omega)
  have h1344 := hN 1344 (by omega)
  have hin : ∀ o n, o + n ≤ 2888 → ∀ q, InRange (frameAt m o) n q → InRange (rspOf m) 2888 q := fun o n hon q hq => by
    by_cases hn0 : n = 0
    · subst hn0
      exact absurd hq (Nat.not_lt_zero _)
    · rw [inRange_iff (by rw [hN o (by omega)]; omega), hN o (by omega)] at hq
      rw [inRange_iff n2]
      omega
  have hPS : psSize = 288 := rfl
  have hVS : vecSize = 24 := rfl
  have hdisj : Statement.TranscriptTier.Disjoint ((rspOf m - BitVec.ofNat 64 S, S) ::
      [(frameAt m 1344, vecSize)] ++ (frameAt m 480, psSize) :: h.blocks) := by
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp]
    have hb : ∀ b ∈ h.blocks, Apart (rspOf m - BitVec.ofNat 64 S) S b.1 b.2 ∧ Apart (frameAt m 1344) vecSize b.1 b.2 ∧
        Apart (frameAt m 480) psSize b.1 b.2 := fun b hb => by
      have := hap.1 b hb
      unfold Apart at this ⊢
      rw [n3] at this ⊢
      rw [h1344, h480]
      omega
    refine ⟨⟨?_, ?_, ?_, fun b hb => h1.apart.1 b (List.mem_cons_of_mem _ hb)⟩, ⟨?_, ?_, fun b hb' => (hb b hb').1⟩,
      ⟨?_, fun b hb' => (hb b hb').2.1⟩, fun b hb' => (hb b hb').2.2, hap.2⟩
    · unfold NoWrap; rw [n3]; omega
    · unfold NoWrap; rw [h1344]; omega
    · unfold NoWrap; rw [h480]; omega
    · unfold Apart; rw [n3, h1344]; omega
    · unfold Apart; rw [n3, h480]; omega
    · unfold Apart; rw [h1344, h480]; omega
  have hown : NotOwned σ [(frameAt m 480, psSize), (frameAt m 1344, vecSize)] := by
    rintro q ⟨r, hr, hq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1.own q ⟨_, List.mem_singleton_self _, hin 480 288 (by decide) q hq⟩
    · exact h1.own q ⟨_, List.mem_singleton_self _, hin 1344 24 (by decide) q hq⟩
  have hcall := ps_call_pre (n := intoProofStack S') h1.rtPre h1.align hS' h1.psAt hdisj hown
    (Fragment.GotApart.sub h1.got (hin 480 288 (by decide))) (hm.df.trans h1.df) hrsp hk1 hs1
  have hmapO : Mapped st1.data.dmem (frameAt m 1344) vecSize := fun i hi => by
    refine hk1 _ ?_
    have hi : i < 24 := hi
    have := h1.frame (1344 + i) (by omega)
    show (m.dmem.get? (rspOf m + BitVec.ofNat 64 1344 + BitVec.ofNat 64 i)).isSome
    rw [addr_add]
    exact this
  have hpre : IntoProofPre rt S' σ sponge proof openings h st1.data := by
    refine ⟨by rw [hrdi, hrsi]; exact hcall, by rw [hrdi]; exact hmapO, ?_⟩
    rw [hrdi]
    exact Fragment.GotApart.sub h1.got (hin 1344 24 (by decide))
  refine call_leafS hpc1 (hI σ sponge proof openings h) hpre (fun st2 hpc2 hsp2 hq => .done _ (.inl ⟨hpc2, st1.data,
      hpre,
    hrdi, hrsi, hrsp, hs1, hS', hq, ?_, fun r hr hne => ?_⟩)) fun st2 hs => .done _ (.inr hs)
  · rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  · obtain ⟨σ', v, ⟨hsv2, -⟩, -⟩ := hq
    refine (hsv2.1 r hr).trans ?_
    obtain ⟨v', hrv⟩ : ∃ v', (r, v') ∈ saved := by
      cases r <;> first | exact absurd rfl hne | exact absurd hr (by decide) | exact ⟨_, by simp [saved]; rfl⟩
    exact (hm.regs _ _ (l5 _ hrv)).trans (hsv _ hrv)

#guard_axioms into_spec

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.IntoProof
