module

public import ProverAsm.Runtime.X64.AllocLone
public import ProverAsm.Runtime.X64.FailStop
public import ProverAsm.Witness.X64.Tramp.Run.Claim

/-!
# The writer's claim, with the calls and the fences that it passes

`run_go` is the claim's walk from its entry to its return. Here the claim runs alone on its thread (`LonePre`), by the program's own steps, and
the walk also shows where it passes on the way: for each task `h`, the store fence at the task's end (`FenceOf`), and for a task below `written`,
where there is a round, the first call of `linear` (`LinearOf`).

`claim_visits` takes the tasks in order. Its parts are `to_linear` (from a task's head to its first round), `c34_visits` and `round_visits`, which
stop at the instruction itself, and `rest_go` (from the first round's end to the task's end).
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Witness.X64.Lanes (LanesSpec)
open ProverAsm.Witness.X64.Linear (LinearSpecIn)
open ProverAsm.Statement.Keccak (linearSym)
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {tb : BitVec 64} {stop : MachineState → Prop} {E : List (BitVec 64 × Nat) → MachineState → Prop}

omit [Host] in
/-- A run from a state with the same bytes leaves what the run from the other one leaves. -/
theorem ran_of_same {bs : List (BitVec 64 × Nat)} {st s s' : MachineState} (h : ∀ a, s.data.dmem.get? a = st.data.dmem.get? a)
    (hr : x.Ran bs st s') : x.Ran bs s s' :=
  ⟨fun q hq ↦ (hr.1 q hq).trans (h q).symm, fun q hq ↦ hr.2 q (by rw [← h q]; exact hq)⟩

omit [Host] in
theorem same_ran {bs : List (BitVec 64 × Nat)} {st s : MachineState} (h : ∀ a, s.data.dmem.get? a = st.data.dmem.get? a) : x.Ran bs st s :=
  ⟨fun q _ ↦ h q, fun q hq ↦ by rw [h q]; exact hq⟩

/-- The task's number in the frame, at RSP+112. -/
theorem taskWord {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs = rs9) (h20 : g 20 = x.fr - 8#64)
    (hw : (⟨4, 120, 8, .var 25⟩ : Write) ∈ c.words) : WordAt st.data.dmem (x.fr + 112#64) 8 (g 25).toNat := by
  have h := knownWord hA hw rfl
  rw [show (c.envAt k g st.data).base 4 = x.fr - 8#64 from (base_rs9 hrs).1.trans h20] at h
  have e : x.fr - 8#64 + BitVec.ofNat 64 120 = x.fr + 112#64 := by bv_omega
  rw [e] at h
  exact h

/-- **A block task's rest after a round**: the segment's `lanes`, the later rounds and the two frees. -/
theorem rest_go (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S') (hlin : LinearSpecIn) {n : Nat} {g : Nat → BitVec 64}
    {st s : MachineState} (h : Eventually (x.tr (blks g)) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c718 (P718 x) g' st' (rtRel x.Oth) ∧ LowEq g g' ∧ rnd g' = rnd g ∧ x.Ran (blks g) st st') s)
    (hs : ∀ a, s.data.dmem.get? a = st.data.dmem.get? a)
    (cont : ∀ g' st', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.Oth) → g' 25 = g 25 → GoTo x tb stop E n [] st') :
    GoTo x tb stop E (n + 2) (blks g) s := by
  have hspec := Round.roundSpec (rt := x.rt) hp hlin
  have rounds : ∀ g1 st1, LowEq g g1 → At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g1 st1 (rtRel x.Oth) →
      Eventually (x.tr (blks g)) (fun st' ↦ x.Ran (blks g) st1 st' ∧
        ∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.Oth) ∧ LowEq g g') st1 := fun g1 st1 he hA ↦ by
    have h4 := rounds_step hp hx hls hspec _ g1 st1 hA le_rfl
    rw [he.blks] at h4
    exact h4.monoR fun _ ⟨r, g', h1, h2⟩ ↦ ⟨r, g', h1, he.trans h2⟩
  have key : Eventually (x.tr (blks g)) (fun st' ↦ x.Ran (blks g) s st' ∧
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g' st' (rtRel x.Oth) ∧ LowEq g g') s := by
    refine h.bindR fun st1 ⟨g1, hA1, he1, hr1, hran1⟩ ↦ ?_
    have hran1 := ran_of_same hs hran1
    have h2 := c718_step hp hx hls hA1
    rw [he1.blks] at h2
    refine h2.bindR fun st2 ⟨hran2, h2⟩ ↦ ?_
    rcases h2 with ⟨g2, hA2, he2, -⟩ | ⟨g2, hA2, he2, -⟩
    · exact (rounds g2 st2 (he1.trans he2) hA2).monoR fun _ ⟨r, h⟩ ↦ ⟨(hran1.trans hran2).trans r, h⟩
    · have h3 := c747_step hp hx hA2
      rw [(he1.trans he2).blks] at h3
      refine h3.bindR fun st3 ⟨hran3, h3⟩ ↦ ?_
      rcases h3 with ⟨g3, hA3, he3, -⟩ | ⟨g3, hA3, he3⟩
      · exact (rounds g3 st3 ((he1.trans he2).trans he3) hA3).monoR fun _ ⟨r, h⟩ ↦ ⟨((hran1.trans hran2).trans hran3).trans r, h⟩
      · exact .done _ ⟨(hran1.trans hran2).trans hran3, g3, hA3, (he1.trans he2).trans he3⟩
  refine AllocGo.run (key.monoR fun st3 ⟨r3, g3, hA3, he3⟩ ↦ .inr ⟨r3, ?_⟩)
  rw [← he3.blks]
  exact frees_go hp hx hA3 fun g5 st5 hA5 e5 ↦ cont g5 st5 hA5 (e5.trans (he3 25 (by decide)))

/-- At the first round of task `t`, the state and `u` held. -/
def AtRound (k : Nat) (x : Ctx) (t : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ g, bs = blks g ∧ At2 k x.m0 48 x.Out (Hh x) c586 (P586 x) g st (rtRel x.Oth) ∧ (g 25).toNat = t

/-- At the end of task `t`, no block held. -/
def AtEnd (k : Nat) (x : Ctx) (t : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  bs = [] ∧ ∃ g, At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g st (rtRel x.Oth) ∧ (g 25).toNat = t

/-- **From the head of a block task to its first round**, which there is when `depth < 24`. -/
theorem to_linear (hstop : ∀ st, ClaimNull (runCalls k) st → stop st) (hp : Placed code k) (hx : Ok x) (hls : LanesSpec x.rt x.S') (hd : x.depth < 24)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth))
    (hw : (g 25).toNat < x.written) : GoTo x tb stop (AtRound k x (g 25).toNat) 2 [] st := by
  refine Go.call (G := fun bs' st2 ↦ ∃ g', At2 k x.m0 48 x.Out (Hh x) c88 (P88 x bs') g' st2 (rtRel x.Oth) ∧ g' 25 = g 25)
    ((head_step (tb := tb) hp hx hA).monoR fun st1 h1 ↦ ?_) fun bs1 st1 ⟨g1, hA1, e1⟩ ↦ ?_
  · rcases h1 with ⟨g1, hA1, e1, -⟩ | ⟨-, h1⟩
    · have h2 := hA1.p.2
      rw [e1] at h2; omega
    · exact .inr h1
  refine Go.call ((c88_step hp hx hA1).monoR fun _ h ↦ h.imp_left (hstop _)) fun bs2 st2 ⟨g2, hA2, e2⟩ ↦ ?_
  refine AllocGo.run ((c94_step hp hx hA2).bindR fun st3 h3 ↦ ?_)
  rcases h3 with h3 | ⟨r3, g3, hA3, e3, rfl⟩
  · exact .done _ (.inl (hstop _ h3))
  refine (c98_step hx (Slice.slice_spec hp) hA3).bindR fun st4 ⟨hA4, r4⟩ ↦ ?_
  refine (c507_step hp hx hls hA4).bindR fun st5 ⟨g5, hA5, he5, r5⟩ ↦ ?_
  have h6 := c557_step hp hx hA5
  rw [he5.blks] at h6
  refine h6.monoR fun st6 ⟨r6, h6⟩ ↦ .inr ⟨((r3.trans r4).trans r5).trans r6, ?_⟩
  rw [AllocGo]
  rcases h6 with ⟨g6, hA6, he6, -⟩ | ⟨h24, -⟩
  · exact .done _ (.inr ⟨⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩, g6, (he5.trans he6).blks.symm, hA6, by
      rw [(he5.trans he6) 25 (by decide), e3, e2, e1]⟩)
  · omega

/-! ## The claim alone on its thread -/

/-- **The store fence of task `h`**: RSP+112 holds the task's number, and one step passes the fence. -/
def FenceOf (k h : Nat) (s : MachineState) : Prop :=
  s.pc = Host.addrOf (k + 37) ∧ WordAt s.data.dmem (rspOf s.data + 112#64) 8 h ∧
    step1 Host.exe s (fun e ↦ e.pc = Host.addrOf (k + 37 + 1))

/-- **A call of `linear` in task `h`**: RSP+112 holds the task's number, the arguments are the frame's first two words, and one step enters
`linear`. -/
def LinearOf (k h : Nat) (s : MachineState) : Prop :=
  WordAt s.data.dmem (rspOf s.data + 112#64) 8 h ∧ s.pc = Host.addrOf (k + 591) ∧
    reg s.data .rdi = BitVec.ofNat 64 (wordOf s.data.dmem (rspOf s.data) 8) ∧
    reg s.data .rsi = BitVec.ofNat 64 (wordOf s.data.dmem (rspOf s.data + 8#64) 8) ∧
    step1 Host.exe s (fun e ↦ e.pc = Kraken.label! linearSym ∧ rspOf e.data = rspOf s.data - 8#64 ∧ retOf e.data = Host.addrOf (k + 592))

/-- The claim returns with `RunPost`, or stops after one of its two `calloc`s failed (`ClaimNull (runCalls k)`), as in the definitions below. -/
def Returns (k : Nat) (x : Ctx) (s : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun e ↦ ClaimNull (runCalls k) e ∨ e.pc = retOf x.m0 ∧ rspOf e.data = rspOf x.m0 + 8#64 ∧ RunPost x e.data) s

/-- The claim passes the fence of task `h` and returns, or stops. -/
def Fences (k : Nat) (x : Ctx) (h : Nat) (s : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun e ↦ ClaimNull (runCalls k) e ∨ FenceOf k h e ∧ Returns k x e) s

/-- The claim calls `linear` in task `h`, passes the task's fence and returns, or stops. -/
def CallsLinear (k : Nat) (x : Ctx) (h : Nat) (s : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun e ↦ ClaimNull (runCalls k) e ∨ LinearOf k h e ∧ Fences k x h e) s

/-- **What the claim does from the head of task `t`.** -/
def Visits (k : Nat) (x : Ctx) (t : Nat) (s : MachineState) : Prop :=
  Returns k x s ∧ ∀ h, t ≤ h → h < x.stop → Fences k x h s ∧ (h < x.written → x.depth < 24 → CallsLinear k x h s)

theorem stop_bind {Stp Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ Q e) e) s) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ Q e) s :=
  h.bindR fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) id

theorem Visits.bind {t : Nat} {s : MachineState} (h : Eventually (step1 Host.exe) (fun e ↦ ClaimNull (runCalls k) e ∨ Visits k x t e) s) : Visits k x t s :=
  ⟨stop_bind (h.monoR fun _ h ↦ h.imp_right (·.1)), fun j h1 h2 ↦
    ⟨stop_bind (h.monoR fun _ h ↦ h.imp_right fun h ↦ (h.2 j h1 h2).1), fun h3 h4 ↦
      stop_bind (h.monoR fun _ h ↦ h.imp_right fun h ↦ (h.2 j h1 h2).2 h3 h4)⟩⟩

variable {σ0 : RtState} {cs K : List (BitVec 64 × Nat)}

/-- The claim alone holds the blocks `bs`. -/
abbrev Lone (x : Ctx) (σ0 : RtState) (K : List (BitVec 64 × Nat)) (bs : List (BitVec 64 × Nat)) (s : MachineState) : Prop :=
  ∃ σ, LoneAt x.rt x.S σ0 x.W [] K x.m0 σ bs s.data

/-- A run inside a segment, as a run of the program. -/
theorem Lone.run (L : LoneLib x.rt tb) (h0 : LonePre x.rt x.S σ0 x.R x.W [] K x.m0) {bs : List (BitVec 64 × Nat)} {s : MachineState}
    (hl : Lone x σ0 K bs s) {Q : MachineState → Prop} (h : Eventually (x.tr bs) (fun s' ↦ x.Ran bs s s' ∧ Q s') s) :
    Eventually (step1 Host.exe) (fun s' ↦ ClaimNull (runCalls k) s' ∨ Lone x σ0 K bs s' ∧ Q s') s := by
  obtain ⟨σ, hl⟩ := hl
  have hg : GoTo x tb (ClaimNull (runCalls k)) (fun bs' s' ↦ bs' = bs ∧ Q s') 0 bs s := by
    rw [GoTo, AllocGo]
    exact h.monoR fun _ h ↦ .inr ⟨h.1, rfl, h.2⟩
  refine (AllocGo.lone L h0 _ _ σ s hl hg).monoR fun s' h ↦ h.imp_right ?_
  rintro ⟨σ', _, h1, rfl, h2⟩
  exact ⟨⟨σ', h1⟩, h2⟩

/-- **From a task's end.** -/
theorem end_visits (L : LoneLib x.rt tb) (h0 : LonePre x.rt x.S σ0 x.R x.W [] K x.m0) (hp : Placed code k) (hx : Ok x) {t : Nat}
    (IH : ∀ g s, Lone x σ0 K [] s → At2 k x.m0 48 x.Out (Hh x) head (Ph x) g s (rtRel x.Oth) → (g 25).toNat = t + 1 → Visits k x (t + 1) s)
    {s : MachineState} (hl : Lone x σ0 K [] s) (hs : AtEnd k x t [] s) : Fences k x t s ∧ Visits k x (t + 1) s := by
  obtain ⟨-, g, hA, rfl⟩ := hs
  have h20 := hA.p.1.1.1
  have hw := taskWord hA rfl h20 (by simp [c34, base])
  have key : Eventually (step1 Host.exe) (fun s1 ↦ ClaimNull (runCalls k) s1 ∨ FenceOf k (g 25).toNat s1 ∧ Visits k x ((g 25).toNat + 1) s1) s := by
    refine (hl.run (k := k) L h0 ((c34_visits hp hx hA).monoR fun s1 h ↦ ⟨same_ran h.1.2.2.1, h⟩)).monoR fun s1 h ↦
      h.imp_right fun ⟨hl1, ⟨hpc, hsp, hsame, hstep⟩, h⟩ ↦ ⟨⟨hpc, ?_, hstep⟩, ?_⟩
    · rw [hsp]
      exact hw.of_agree fun i _ ↦ hsame _
    · refine .bind ((hl1.run (k := k) L h0 (h.monoR fun s2 h ↦ ⟨ran_of_same hsame h.1, h.2⟩)).bindR fun s2 h ↦ ?_)
      rcases h with h | ⟨hl2, ⟨g2, hA2, e2⟩ | ⟨g2, hA2, e2⟩⟩
      · exact .done _ (.inl h)
      · exact .done _ (.inr (IH g2 s2 hl2 hA2 e2))
      · refine .done _ (.inr ⟨(hl2.run (k := k) L h0 (c846_exit hp hx hA2)).monoR fun _ h ↦ h.imp_right (·.2), fun j h1 h2 ↦ ?_⟩)
        omega
  exact ⟨key.monoR fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, h.2.1⟩, .bind (key.monoR fun _ h ↦ h.imp_right (·.2))⟩

/-- **The claim's tasks from `t` on**, from the loop's head. -/
theorem claim_visits (L : LoneLib x.rt tb) (h0 : LonePre x.rt x.S σ0 x.R x.W [] K x.m0) (hp : Placed code k) (hx : Ok x)
    (hls : LanesSpec x.rt x.S') (hlin : LinearSpecIn) : ∀ (n : Nat) (g : Nat → BitVec 64) (s : MachineState), Lone x σ0 K [] s →
      At2 k x.m0 48 x.Out (Hh x) head (Ph x) g s (rtRel x.Oth) → x.stop - (g 25).toNat ≤ n → Visits k x (g 25).toNat s
  | n, g, s, hl, hA, hn => by
    have ht := hA.p.2.1.2.1
    have IH : ∀ g' s', Lone x σ0 K [] s' → At2 k x.m0 48 x.Out (Hh x) head (Ph x) g' s' (rtRel x.Oth) → (g' 25).toNat = (g 25).toNat + 1 →
        Visits k x ((g 25).toNat + 1) s' := fun g' s' hl' hA' e ↦ by
      cases n with
      | zero => omega
      | succ n => exact e ▸ claim_visits L h0 hp hx hls hlin n g' s' hl' hA' (by omega)
    have fin : ∀ s', (∃ σ' bs', LoneAt x.rt x.S σ0 x.W [] K x.m0 σ' bs' s'.data ∧ AtEnd k x (g 25).toNat bs' s') →
        Fences k x (g 25).toNat s' ∧ Visits k x ((g 25).toNat + 1) s' := by
      rintro s' ⟨σ', bs', h1, h2⟩
      obtain rfl := h2.1
      exact end_visits L h0 hp hx IH ⟨σ', h1⟩ h2
    have atEnd : ∀ {g' : Nat → BitVec 64} {s' : MachineState}, At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' s' (rtRel x.Oth) → g' 25 = g 25 →
        GoTo x tb (ClaimNull (runCalls k)) (AtEnd k x (g 25).toNat) 0 [] s' := fun {g' s'} h e ↦ by
      rw [GoTo, AllocGo]
      exact .done _ (.inr ⟨⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩, rfl, g', h, by rw [e]⟩)
    obtain ⟨σ, hσ⟩ := hl
    have all := (AllocGo.lone L h0 _ _ σ s hσ (task_go (tb := tb) (fun _ h ↦ h) hp hx hls hlin hA fun _ _ ↦ atEnd)).monoR
      fun s' h ↦ h.imp_right (fin s')
    have later := Visits.bind (all.monoR fun _ h ↦ h.imp_right (·.2))
    refine ⟨later.1, fun h h1 h2 ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    swap
    · exact later.2 h h1 h2
    refine ⟨stop_bind (all.monoR fun _ h ↦ h.imp_right (·.1)), fun h3 h4 ↦ ?_⟩
    -- the first call of `linear`
    refine (AllocGo.lone L h0 _ _ σ s hσ (to_linear (fun _ h ↦ h) hp hx hls h4 hA h3)).bindR fun s1 h ↦ ?_
    rcases h with h | ⟨σ1, _, hl1, g1, rfl, hA1, e1⟩
    · exact .done _ (.inl h)
    obtain ⟨hin, hpre, after⟩ := c586_site hx hA1
    have h20 := hA1.p.1.1.1.1.1
    have hw := taskWord hA1 rfl h20 (by simp [c586, base, roundWords, blockWords, taskWords])
    have hsp : rspOf s1.data = x.fr := rsp_cut hA1 rfl rfl h20
    have hv := Round.round_visits (rt := x.rt) hp hlin hin hpre
    rw [show (⟨s1.data, Host.addrOf (k + 586)⟩ : MachineState) = s1 from by
      obtain ⟨d, pc⟩ := s1; exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA1.pc.symm] at hv
    refine (Lone.run (k := k) L h0 ⟨σ1, hl1⟩ (hv.monoR fun s2 h ↦ ⟨same_ran h.1.2.2.1, h⟩)).monoR fun s2 h ↦ h.imp_right ?_
    rintro ⟨⟨σ2, hl2⟩, ⟨hpc, hsp2, hsame, hdi, hsi, hstep⟩, hrest⟩
    have words : ∀ o, wordOf s2.data.dmem (rspOf s2.data + o) 8 = wordOf s1.data.dmem (rspOf s1.data + o) 8 := fun o ↦ by
      simp only [wordOf, hsame, hsp2]
    refine ⟨⟨?_, hpc, ?_, ?_, hstep⟩, ?_⟩
    · rw [hsp2, hsp, ← e1]
      exact hw.of_agree fun i _ ↦ hsame _
    · have := words 0#64
      rw [BitVec.add_zero, BitVec.add_zero] at this
      rw [this, hdi, Tramp.frameWord, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [words, hsi]
      rfl
    · refine stop_bind ((AllocGo.lone L h0 _ _ σ2 s2 hl2 (rest_go (E := AtEnd k x (g 25).toNat) (stop := ClaimNull (runCalls k)) (n := 0) hp hx hls
        hlin (after s2 hrest) hsame fun g' s' h e ↦ ?_)).monoR fun s' h ↦ h.imp_right fun h ↦ (fin s' h).1)
      exact atEnd h (BitVec.eq_of_toNat_eq (by rw [e, e1]))

omit [Host] in
/-- The claim holds no block that its caller gave it: the caller's blocks are all others. -/
theorem lonePre_nil [Kraken.Labels] (h : LonePre x.rt x.S σ0 x.R x.W cs K x.m0) : LonePre x.rt x.S σ0 x.R x.W [] (cs ++ K) x.m0 :=
  ⟨h.rt, h.live, fun _ ⟨_, hb, _⟩ ↦ (nomatch hb), fun p hp ↦ ⟨(h.use p hp).1, fun hz ↦ (h.use p hp).2
    (hz.imp_right (Or.imp_right fun ⟨_, hb, _⟩ ↦ (nomatch hb)))⟩, h.got, h.hole⟩

/-- **The writer's claim alone on its thread**, from its entry: it returns with `RunPost`, and passes the fence of each of its tasks and, where
there is a round, a call of `linear` for each task below `written`; or it stops after one of its two `calloc`s failed. -/
theorem run_visits (L : LoneLib x.rt tb) (h0 : LonePre x.rt x.S σ0 x.R x.W cs K x.m0) (hp : Placed code k) (hx : Ok x)
    (hls : LanesSpec x.rt x.S') (hlin : LinearSpecIn) : Visits k x x.start ⟨x.m0, Host.addrOf k⟩ := by
  have h0 := lonePre_nil h0
  refine .bind ((Lone.run (k := k) (Q := fun s ↦ ∃ g, At2 k x.m0 48 x.Out (Hh x) head (Ph x) g s (rtRel x.Oth) ∧ (g 25).toNat = x.start) L h0
    ⟨σ0, h0.start⟩ ((to_c10 hp hx).bindR fun _ ⟨_, hA1, r1⟩ ↦ (c10_step hp hx hA1).monoR fun st2 ⟨g2, hA2, e2, r2⟩ ↦
      ⟨r1.trans r2, g2, hA2, e2⟩)).monoR fun s h ↦ h.imp_right fun ⟨hl, g, hA, e⟩ ↦ ?_)
  exact e ▸ claim_visits L h0 hp hx hls hlin _ g s hl hA le_rfl

#guard_axioms run_visits

end

end

end ProverAsm.Witness.X64.Tramp.Run
