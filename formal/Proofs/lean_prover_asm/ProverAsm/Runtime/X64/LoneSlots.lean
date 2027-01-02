module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Runtime.X64.AllocLone
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A job with slots run by the thread itself (x86-64)

A function calls such a job's trampoline itself, on all tasks, where the pool is not worth it. The contract that the pool gets (`ClaimRunSlots`) is then the run of one claim of worker 0
on the C library's contracts: `ClaimRunSlots.lone`. `LoneRet` is what it leaves: the worker's slot is after this claim, the others are as they were, and the claim's blocks are new.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym Topo

set_option Elab.async false

@[expose] public section

/-- **The return** at `s` of a trampoline called at `m` with all tasks, in one claim `cl` of worker 0, which wrote `G`, with the runtime at `σ'` and the claim's blocks `bs`. -/
structure LoneRet [Kraken.Labels] (rt : Runtime) (S T : Nat) (K : Slots) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (cl : Claim) (G : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (σ' : RtState) (bs : List (BitVec 64 × Nat))
    (s : MachineState) : Prop where
  pc : s.pc = retOf m
  rsp : rspOf s.data = rspOf m + 8#64
  df : s.data.df = false
  post : RtPost rt S σ σ' G m s.data
  gift : NoGift σ σ' m
  hole : HoleKept m s.data
  live : ∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ b ∈ bs
  new : ∀ b ∈ bs, b ∉ σ.live ∧ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone
  slot : ∀ w < T, K.I w ([cl].filter (·.worker == w)) s.data.dmem
  held : ∀ b ∈ K.H 0 s.data.dmem, b ∈ bs
  empty : ∀ w < T, w ≠ 0 → K.H w s.data.dmem = []
  val : Q cl bs s.data.dmem

/-- **What such a call finds**: the job's bytes and the thread's number are data memory, none of the runtime's, and off the claim's stack. -/
structure LoneSees [Kraken.Labels] (S : Nat) (J : BitVec 64 → Prop) (cell : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  job : ∀ x, J x → (m.dmem.get? x).isSome ∧ ¬ σ.own x ∧ GotApart x 1 ∧ ¬ scratchRet m S x
  num : ∀ x, InRange cell 8 x → (m.dmem.get? x).isSome ∧ ¬ σ.own x ∧ ¬ J x ∧ ¬ scratchRet m S x
  zero : WordAt m.dmem cell 8 0
  wrap : NoWrap cell 8

end

public section

theorem some_not_none {α : Type} {o : Option α} (h : o.isSome) : ¬ o.isNone := by
  cases o
  · cases h
  · exact Bool.false_ne_true

/-- **The trampoline's call with all tasks**, `m` its entry: to a stop, or to its return. -/
theorem ClaimRunSlots.lone [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    {N : Claim → Nat} {stop : MachineState → Prop} {σ : RtState} {m : MachineData} (hrun : ClaimRunSlots rt S T tbs True job cell J K R W Q N stop m.dmem) (hU : SlotUse T job.tasks J K R W Q m.dmem) (L : LoneLib rt (tbs 0))
    (hcell : cell = tbs 0 + addrOf workerIdDtpoffLabel) (hT : 0 < T) (h0 : 0 < job.tasks) (p1 : reg m .rdi = job.data) (p2 : reg m .rsi = 0) (p3 : (reg m .rdx).toNat = job.tasks) (p6 : (rspOf m).toNat % 16 = 8) (p7 : m.df = false)
    (hrt : RtPre rt S σ m) (hhu : HoleUnmapped m.dmem) (hJ : LoneSees S J cell σ m) (hsub : ∀ cl x, ClaimOf T job.tasks cl → R cl x ∨ W cl x → J x) :
    Eventually (step1 Host.exe) (fun s ↦ stop s ∨ ∃ σ' bs, LoneRet rt S T K Q ⟨0, job.tasks, 0⟩ (fun q ↦ W ⟨0, job.tasks, 0⟩ q ∨ InRange (rspOf m) 8 q) σ m σ' bs s) ⟨m, job.entry⟩ := by
  let cl : Claim := ⟨0, job.tasks, 0⟩
  have hcl : ClaimOf T job.tasks cl := ⟨h0, Nat.le_refl _, hT⟩
  have hH0 : K.H 0 m.dmem = [] := (hU.init 0 hT).1
  have hself : ∀ {x l i}, l ∈ runtimeSyms → i < 8 → GotApart x 1 → x ≠ gotAddr l + BitVec.ofNat 64 i := fun {x l i} hl hi hg e ↦ hg l hl i hi (by rw [← e]; exact inRange_self Nat.one_pos)
  have hstkG : ∀ x, scratchRet m S x → GotApart x 1 := fun x hx l hl i hi hin ↦ hrt.2.2.2.2.2 l hl i hi (by
    have e : gotAddr l + BitVec.ofNat 64 i = x := by
      have h : (gotAddr l + BitVec.ofNat 64 i - x).toNat < 1 := hin
      have h : gotAddr l + BitVec.ofNat 64 i - x = 0#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)
      rw [← BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) x, h, BitVec.zero_add]
    rw [e]; exact hx)
  have hnum : ∀ {x}, Num (tbs 0) x → InRange cell 8 x := fun hx ↦ by rw [hcell]; exact hx
  have hgo := hrun cl hcl m []
    ⟨p1, by rw [p2]; rfl, p3, hrt.1, p6, fun x hx hj ↦ (hJ.job x hj).2.2.2 hx, hJ.zero, trivial, trivial, p7⟩
    ⟨fun l hl ↦ ⟨(hrt.2.2.2.2.1.1 l hl).1, (hrt.2.2.2.2.1.1 l hl).2.1⟩, hstkG⟩
    (fun _ ↦ ⟨hcell ▸ hJ.zero, hcell ▸ hJ.wrap, fun x hx ↦ (hJ.num x (hnum hx)).2.2.2, fun x hx ↦ (hJ.num x (hnum hx)).2.2.1⟩) (fun x hx ↦ (hJ.job x hx).1) hhu (fun _ _ ↦ rfl) (hU.init 0 hT).2
    (by rw [show cl.worker = 0 from rfl, hH0]; exact ⟨fun b hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ absurd hb List.not_mem_nil⟩)
  have hWs : ∀ {x}, K.Wr W m cl x → W cl x := fun {x} hx ↦ hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [show cl.worker = 0 from rfl, hH0] at hb; exact absurd hb List.not_mem_nil
  have hWJ : ∀ {x}, K.Wr W m cl x → J x := fun hx ↦ hsub cl _ hcl (.inr (hWs hx))
  have hnz : ∀ {x}, (m.dmem.get? x).isSome → ¬ σ.own x → ¬ Topo.Zone σ [] m x := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (some_not_none h1) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hz : ∀ {x}, Topo.Zone σ [] m x → σ.own x ∨ (m.dmem.get? x).isNone := fun hz ↦ hz.imp_right fun hz ↦ hz.elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have hp : LonePre rt S σ (RdNum True (tbs 0) (R cl)) (K.Wr W m cl) [] σ.live m := {
    rt := hrt
    live := .refl _
    off := fun x ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
    use := fun x hx ↦ by
      rcases hx with (hx | ⟨_, hx⟩) | hx
      · have := hJ.job x (hsub cl x hcl (.inl hx)); exact ⟨this.1, hnz this.1 this.2.1⟩
      · have := hJ.num x (hnum hx); exact ⟨this.1, hnz this.1 this.2.1⟩
      · have := hJ.job x (hWJ hx); exact ⟨this.1, hnz this.1 this.2.1⟩
    got := fun l hl i hi hx ↦ hself hl hi (hJ.job _ (hWJ hx)).2.2.1 rfl
    hole := hhu }
  refine (AllocGo.lone L hp _ [] σ ⟨m, job.entry⟩ hp.start hgo).monoR fun st h ↦ h.imp_right fun ⟨σ', bs, A, D1, D2, D3, D4, ⟨D5, D6, D7⟩, _⟩ ↦ ⟨σ', bs, ?_⟩
  have hold : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ A.live.mem_iff.mpr (List.mem_append_right _ hb)
  have hnd : (bs ++ σ.live).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := (A.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp A.body.at_.2.1.2.1
  have hfresh : ∀ b ∈ bs, b ∉ σ.live := fun b hb hl ↦ by
    have hap := (List.pairwise_append.mp hnd).2.2 b hb b hl
    have := (A.body.at_.2.1.2.2 b (hold b hl)).2.2.2.2.1
    unfold Apart at hap
    omega
  -- The other workers' slots are as they were: empty.
  have hoth : ∀ w < T, w ≠ 0 → K.H w st.data.dmem = [] ∧ K.I w [] st.data.dmem := fun w hw hne ↦ by
    have hl : ∀ x, K.V w x → st.data.dmem.get? x = m.dmem.get? x := fun x hx ↦ by
      have hj := hJ.job x (hU.slot w x hw hx)
      exact A.body.same _ fun hx' ↦ hx'.elim (hnz hj.1 hj.2.1) fun hx' ↦ hx'.elim (fun hx' ↦ hne (hU.mine cl w x hcl hw (hWs hx') hx).symm) hj.2.2.2
    have hl' : ∀ x, K.V w x ∨ InWords (K.H w m.dmem) x → st.data.dmem.get? x = m.dmem.get? x := fun x hx ↦ hl x (hx.resolve_right fun ⟨b, hb, _⟩ ↦ by rw [(hU.init w hw).1] at hb; exact absurd hb List.not_mem_nil)
    exact ⟨(hU.blocks w _ _ hl').trans (hU.init w hw).1, hU.keep w [] _ _ (hU.init w hw).2 hl'⟩
  refine
    { pc := D1
      rsp := D2
      df := D4
      post := ⟨⟨D3, fun x hx hm ↦ A.body.kept x (fun h ↦ (hz h).elim (fun h ↦ hx (.inl h)) (some_not_none hm)) hm⟩, A.body.at_.1, A.body.at_.2.1, fun x hx ↦ A.body.same x fun h ↦ hx ?_, fun x hx ↦ (hz (A.body.own x hx)).imp_right .inl, A.body.at_.2.2, A.body.thr⟩
      gift := fun x hx ↦ hz (A.body.own x hx)
      hole := A.body.hole
      live := fun b ↦ by rw [A.live.mem_iff, List.mem_append]; exact or_comm
      new := fun b hb ↦ ⟨hfresh b hb, fun x hx ↦ hz ((A.body.new b (A.live.mem_iff.mpr (List.mem_append_left _ hb))).resolve_left (hfresh b hb) x hx)⟩
      slot := fun w hw ↦ by
        rcases Nat.eq_zero_or_pos w with rfl | h
        · exact D7 [] (hU.init 0 hT).2
        · have e : [cl].filter (·.worker == w) = [] := by simp [cl]; omega
          rw [show [(⟨0, job.tasks, 0⟩ : Claim)].filter (·.worker == w) = [] from e]
          exact (hoth w hw (by omega)).2
      held := fun b hb ↦ (D6 b hb).resolve_left fun h ↦ by rw [show cl.worker = 0 from rfl, hH0] at h; exact absurd h List.not_mem_nil
      empty := fun w hw hne ↦ (hoth w hw hne).1
      val := D5 }
  rcases h with h | h | h
  · exact (hz h).elim .inl fun h ↦ .inr (.inr (.inr h))
  · exact .inr (.inr (.inl (.inl (hWs h))))
  · have hs := hrt.1.1
    have hw := hrt.1.2.1
    have e : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) |>.trans (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    unfold scratchRet at h
    rw [inRange_iff (by rw [e]; omega), e] at h
    by_cases hlt : x.toNat < (rspOf m).toNat
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [e]; omega), e]
      omega
    · refine .inr (.inr (.inl (.inr ?_)))
      rw [inRange_iff (by omega)]
      omega

end

#guard_axioms ClaimRunSlots.lone

end ProverAsm.Runtime
