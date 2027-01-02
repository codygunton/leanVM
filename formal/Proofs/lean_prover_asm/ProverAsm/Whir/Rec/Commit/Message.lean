module

public import ProverAsm.Whir.Rec.Commit.Encode
import ProverAsm.Heavy

/-!
# The encode without a gathered pass: the call of `DeepPass::with_message` (x86-64)

- `msgArgs`: the call's arguments. `message_plain`: the clauses of its precondition that are not of the sink.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The arguments of `with_message`**: the record at 3136, the message in the polynomial's buffer `q`. -/
def msgArgs [Kraken.Labels] (m0 : MachineData) (L rate : Nat) (q : BitVec 64) (p : Array E) : WithMessageArgs := ⟨L + rate, 48, rate, fr m0 3136, q, polyWords p, recSink m0⟩

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L rate c : Nat} {p : Array E} {q ev tb' : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem msg_vt : (withMessageVtableLabel, (transformVtables.lookup withMessageVtableLabel).getD "") ∈ transformVtables := by decide +kernel

private theorem slot_ro [Kraken.Labels] {l x : Label} (h : (l, x) ∈ transformVtables) : ((addrOf l + BitVec.ofNat 64 vtableCall, 8) : BitVec 64 × Nat) ∈ callerRo := vtable_ro h

/-- The regions of the call's arguments are the body's. -/
theorem message_place (hq : (q, c) ∈ own) (hc : 24 * p.size ≤ c) (hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ own) : ∀ r ∈ (msgArgs m0 L rate q p).regions (fr m0 1504) ev tb', Place m0 own r := fun r hr ↦ by
  simp only [WithMessageArgs.regions, msgArgs, nttRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, polyWords_len] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨3136, rfl, show 3136 + 80 + 48 ≤ recFrame by decide⟩
  · exact .inr ⟨_, hq, rfl, by show 8 * (3 * p.size) ≤ c; omega⟩
  · exact .inl ⟨1504, rfl, show 1504 + 48 + 48 ≤ recFrame by decide⟩
  · exact .inr ⟨_, hT _ List.mem_cons_self, rfl, Nat.le_refl _⟩
  · exact .inr ⟨_, hT _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, Nat.le_refl _⟩

private theorem message_ro (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) :
    RoAt S σ T pool wp tb cell sc taken a.ps m0 (tableRegions runLayersTables ++ withMessageRo (msgArgs m0 L rate q p)) := (enc_ro hE hI).sub fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩))
  · simp only [withMessageRo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_right _ inTaskIndex_ro)
    · exact List.mem_append_left _ (List.mem_append_right _ scratchIndex_ro)
    · exact List.mem_append_left _ (List.mem_append_right _ (slot_ro msg_vt))
    · exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem ro_pos : ∀ r ∈ tableRegions runLayersTables ++ withMessageRo (msgArgs m0 L rate q p), 0 < r.2 := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact transform_pos t (List.mem_append_left _ ht)
  · simp only [withMessageRo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _

private theorem message_pos (hp0 : 0 < p.size) (l1 : 0 < 8 * (nttEvals (L + rate)).length) (l2 : 0 < tableBytes * (L + rate)) : ∀ r ∈ (msgArgs m0 L rate q p).regions (fr m0 1504) ev tb', 0 < r.2 := fun r hr ↦ by
  simp only [WithMessageArgs.regions, msgArgs, nttRegions, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, polyWords_len] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact Nat.succ_pos _
  · show 0 < 8 * (3 * p.size); omega
  · exact Nat.succ_pos _
  · exact l1
  · exact l2

private theorem message_apart (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m)
    (hS : recFrame + 8 ≤ S) (hp0 : 0 < p.size) (hq : (q, c) ∈ own) (hc : 24 * p.size ≤ c) (hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ own) (hne : (q, c) ∉ tabBlocks ev tb' (L + rate)) (hnt : (tabBlocks ev tb' (L + rate)).Nodup) :
    ((msgArgs m0 L rate q p).regions (fr m0 1504) ev tb').Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have H := home_of hE hI htb
  have h1 := hT _ List.mem_cons_self
  have h2 := hT _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have live0 : ∀ b ∈ own, 0 < b.2 := fun b hb ↦ (hk.la.2.2 _ (hk.own.live _ hb)).2.2.2.2.1
  have l1 := live0 _ h1
  have l2 := live0 _ h2
  simp only [WithMessageArgs.regions, msgArgs, nttRegions, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, polyWords_len, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true,
    false_implies, implies_true]
  have s0 : 0 < 8 * (3 * p.size) := by omega
  have s1 : 8 * (3 * p.size) ≤ c := by omega
  have n1 : (q, c) ≠ (ev, 8 * (nttEvals (L + rate)).length) := fun h ↦ hne (h ▸ List.mem_cons_self)
  have n2 : (q, c) ≠ (tb', tableBytes * (L + rate)) := fun h ↦ hne (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have n3 : (ev, 8 * (nttEvals (L + rate)).length) ≠ (tb', tableBytes * (L + rate)) := fun h ↦ (List.nodup_cons.mp hnt).1 (h ▸ List.mem_cons_self)
  exact ⟨⟨apart_held H hk hS (by decide) (by decide) hq s0 s1, apart_frame H hk hS (by decide) (by decide) (.inr (by decide)), apart_held H hk hS (by decide) (by decide) h1 l1 (Nat.le_refl _),
      apart_held H hk hS (by decide) (by decide) h2 l2 (Nat.le_refl _)⟩,
    ⟨(apart_held H hk hS (o := 1504) (n := 48) (by decide) (by decide) hq s0 s1).symm, apart_blocks hk hq h1 n1 s0 s1 l1 (Nat.le_refl _), apart_blocks hk hq h2 n2 s0 s1 l2 (Nat.le_refl _)⟩,
    ⟨apart_held H hk hS (by decide) (by decide) h1 l1 (Nat.le_refl _), apart_held H hk hS (by decide) (by decide) h2 l2 (Nat.le_refl _)⟩, apart_blocks hk h1 h2 n3 l1 (Nat.le_refl _) l2 (Nat.le_refl _)⟩

/-- **The clauses of the call's precondition that are not of the sink.** -/
theorem message_plain (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) taken a.ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S) (hL : 1 ≤ L) (hN : L + rate ≤ 48) (hr : 1 ≤ rate) (hp : p.size = 2 ^ (L + 4))
    (hplan : planDeepStart T (L + rate) 48 rate = rate) (hq : (q, c) ∈ own) (hc : 24 * p.size ≤ c) (hT : ∀ b ∈ tabBlocks ev tb' (L + rate), b ∈ own) (hne : (q, c) ∉ tabBlocks ev tb' (L + rate))
    (hnt : (tabBlocks ev tb' (L + rate)).Nodup) (hntt : NttAt m.dmem (fr m0 1504) ev tb' (L + rate)) (hes : EsAt m.dmem q p.toList) (rdi : reg m .rdi = fr m0 3136) (rsi : reg m .rsi = fr m0 1504) (rdx : reg m .rdx = 0)
    (rcx : reg m .rcx = q) (r8 : (reg m .r8).toNat = 3 * p.size) (hself : (msgArgs m0 L rate q p).SelfAt ((msgArgs m0 L rate q p).enc.blockLog T) m.dmem) :
    MessagePlain rt Sr σ' T pool wp cell { sc with lines := lines' } (msgArgs m0 L rate q p) ev tb' m := by
  have H := home_of hE hI htb
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  have h8 : 8 ≤ recFrame + 8 := by decide
  have R := message_ro (L := L) (rate := rate) (q := q) (p := p) hE hI
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := enc_data hE hI H hk h8 hSr
  have hpl := message_place (m0 := m0) hq hc hT
  have hlent := place_lent H hk hSr hpl
  have h1 := hT _ List.mem_cons_self
  have h2 := hT _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have live0 : ∀ b ∈ own, 0 < b.2 := fun b hb ↦ (hk.la.2.2 _ (hk.own.live _ hb)).2.2.2.2.1
  have hp0 : 0 < p.size := hp ▸ Nat.two_pow_pos _
  have l1 := live0 _ h1
  have l2 := live0 _ h2
  have hpos' := message_pos (ev := ev) (tb' := tb') (m0 := m0) (L := L) (rate := rate) (q := q) hp0 l1 l2
  have hpw := message_apart hE hI htb hk hS hp0 hq hc hT hne hnt
  have z : ∀ r ∈ (msgArgs m0 L rate q p).regions (fr m0 1504) ev tb', ¬ r.2 = 0 := fun r hr ↦ Nat.ne_of_gt (hpos' r hr)
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk.task_now H (fun hx ↦ hI.inTaskOff (.inl hx)) h8 hSr
  have hX : Scratches.tbs { sc with lines := lines' } 0 + addrOf inTaskDtpoffLabel = tb + addrOf inTaskDtpoffLabel := congrArg (· + addrOf inTaskDtpoffLabel) htb
  have hit : m.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
    have := hk.inTask.byte (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hvt := t2 _ msg_vt
  have hraw := hE.pre.2.2.2.2.1.1.1.1
  have hsc : ScratchPre T { sc with lines := lines' } ((msgArgs m0 L rate q p).regions (fr m0 1504) ev tb' ++ tableRegions runLayersTables ++ withMessageRo (msgArgs m0 L rate q p)) := by
    rw [List.append_assoc]; exact hlent.scratchPre H hk h48 R
  exact {
    df := hk.df
    align := (hk.rule H (by decide) hS).1
    runtime := hk.rtPre H h8 hSr
    poolReady := hk.ready
    self := rdi
    record := hself
    ntt := by rw [rsi]; exact hntt
    noOut := rdx
    msgPtr := rcx
    msgLen := by rw [r8]; exact (polyWords_len p).symm
    msg := message_ks hes
    msgNe := (hk.la.2.2 _ (hk.own.live _ hq)).2.2.1
    len := by
      show (polyWords p).length = 2 ^ (L + rate - rate) * 48
      rw [polyWords_len, hp, Nat.add_sub_cancel, Nat.pow_add]
      omega
    lanes := by show 0 < 48 ∧ 48 ≤ 4096; decide
    rate := ⟨hr, by show rate < L + rate; omega, hN⟩
    plan := hplan
    tables := fun t ht ↦ t1 t (List.mem_append_left _ ht)
    vtable := hvt
    sinkSlot := t3
    sinkNe := fun h ↦ by
      have h3 := frame_nat H hk hS (o := 136) (by decide)
      have h4 := congrArg BitVec.toNat h
      change (fr m0 136).toNat = 0 at h4
      have := H.rsp
      omega
    inTaskIndex := t4
    scratchIndex := t5
    dtpoff := hE.jobs.2.2.2.2.2.2.2.2.2.1
    cxa := hE.jobs.2.2.2.2.2.2.2.2.2.2
    regions := by rw [rsi]; exact hlent.regionsRo H hk h48 h8 hSr (fun r hr h ↦ absurd h (z r hr)) hpw R (ro_pos (m0 := m0)) fun r hr h ↦ absurd h (z r hr)
    scratch := by rw [rsi]; exact hsc
    scrStack := fun _ hx ↦ hk.scr_stack H h8 hSr hx
    panic := by
      rw [rsi]
      have := hlent.panicFree H hk h48 h8 hSr hraw R
      rwa [← List.append_assoc] at this
    rodata := fun r hr ↦ (List.mem_append.mp hr).elim (R.rodataSafe H hk r) (hk.panicSafe H r)
    shared := by
      rw [rsi, List.append_assoc]
      exact hlent.sharedApart H hk h48 h8 hSr R
    inTask := by rw [hX]; exact hit
    inTaskOff := by
      rw [hX, rsi]
      refine ⟨k2, hI.inTaskGot, k3, fun hx ↦ ?_⟩
      rw [List.append_assoc, List.append_assoc] at hx
      rcases inRegions_append.mp hx with hx | hx
      · exact k4 hx
      · rcases inRegions_append.mp hx with hx | hx
        · exact (hlent.now H hk h48 hx).2.2.2.2.1 rfl
        · exact (R.free _ hx).2.2.2 rfl
    inTaskPool := by
      rw [hX]
      exact ⟨k5, fun _ ↦ hI.inTaskRo⟩ }

end

end

#guard_axioms message_plain

end ProverAsm.Whir.Rec.Commit
