module

public import ProverAsm.Runtime.AllocCallee
public import ProverAsm.Runtime.X64.LoneDisp
public import ProverAsm.Runtime.X64.Topology.Body

/-!
# An allocating function outside a dispatch (x86-64)

`AllocGo` is the walk of a function that a claim calls, for any other claims that run beside it. In the sequential proof the same
function runs alone, on the C library's contracts (`LoneLib`), so its walk gives a sequential contract too. No second proof of
its code is needed.

- `LoneAt`: a state of the function, which holds the blocks `bs`: the runtime is in the state `σ`, and `Topo.Body` says what changed since
  the entry. The live blocks are exactly the function's and the caller's others `K`.
- `LonePre`: what the caller shows of the bytes `R` and `W` and of the blocks `cs` at the entry.
- `LonePre.seen`, `LonePre.held`: the entry as a claim's callee has it. `LoneAt.post`, `LoneAt.handed`: the return as the runtime's contracts
  have it.
- `AllocGo.lone`: the walk as a run of the program, to a stop or to its end in such a state.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped not_isNone_of_isSome scratchRet_iff scratch_iff toNat_add_of_lt)

@[expose] public section

/-- **What the caller of such a function shows**: the runtime's precondition; its blocks `cs` are live and off the function's stack; the bytes
`R` and `W` are data memory that no callee may find, and `W` is in no GOT slot of the runtime's; no byte of the hole is data memory. -/
structure LonePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R W : BitVec 64 → Prop) (cs K : List Blk) (m0 : MachineData) :
    Prop where
  rt : RtPre rt S σ0 m0
  live : σ0.live.Perm (cs ++ K)
  off : ∀ p, InBlks cs p → ¬ scratchRet m0 S p
  use : ∀ p, R p ∨ W p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 cs m0 p
  got : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)
  hole : HoleUnmapped m0.dmem

/-- What the function writes outside its blocks. -/
abbrev LoneWr (S : Nat) (W : BitVec 64 → Prop) (m0 : MachineData) (p : BitVec 64) : Prop := W p ∨ scratchRet m0 S p

/-- **A state `m` of the function** entered at `m0`, which holds the blocks `bs`. -/
structure LoneAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (W : BitVec 64 → Prop) (cs K : List Blk) (m0 : MachineData)
    (σ : RtState) (bs : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 cs (LoneWr S W m0) K m0 σ bs m
  live : σ.live.Perm (bs ++ K)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' n : Nat} {σ0 σ σ' : RtState} {R W G X : BitVec 64 → Prop}
  {cs K bs tk gv L : List Blk} {m0 m m' : MachineData} {p q : BitVec 64}

theorem LonePre.wr (h : LonePre rt S σ0 R W cs K m0) : WrOk σ0 cs m0 (LoneWr S W m0) :=
  ⟨fun p hp ↦ hp.elim (fun hp ↦ h.use p (.inr hp)) fun hp ↦ ⟨stackOk_mapped h.rt.1 hp, zone_off_stack h.rt h.off hp⟩,
    fun l hl i hi hp ↦ hp.elim (h.got l hl i hi) (h.rt.2.2.2.2.2 l hl i hi)⟩

/-- The entry. -/
theorem LonePre.start (h : LonePre rt S σ0 R W cs K m0) : LoneAt rt S σ0 W cs K m0 σ0 cs m0 := ⟨Body.start h.rt h.live, h.live⟩

/-- The function's own bytes but its blocks are off what a callee may find. -/
theorem LonePre.out (h : LonePre rt S σ0 R W cs K m0) (hp : R p ∨ W p ∨ scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 cs m0 p := by
  rcases hp with hp | hp | hp
  · exact h.use p (.inl hp)
  · exact h.wr.1 p (.inl hp)
  · exact h.wr.1 p (.inr hp)

/-- A GOT slot of the runtime's is data memory, not the runtime's and in no live block. -/
theorem heapGot_off {d : DataMem} (h : GotSlots σ d) (hq : HeapGot q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨l, hl, -, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_off hin
  exact ⟨(h.1 l hl).1.1 i hi, (h.1 l hl).2.2 i hi, fun b hb ↦ h.2.1 b hb l hl i hi⟩

/-- **What the function reads** is data memory, and the runtime owns none of it. -/
theorem LoneAt.rd (h : LoneAt rt S σ0 W cs K m0 σ bs m) (h0 : LonePre rt S σ0 R W cs K m0) (hq : AllocRd S R W m0 bs q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  have hz : (m0.dmem.get? q).isSome ∧ ¬ Zone σ0 cs m0 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun ⟨h1, h2⟩ ↦
    ⟨h.body.kept q h2 h1, fun ho ↦ h2 (h.body.own q ho)⟩
  rcases hq with hq | hq | hq | hq | hq
  · exact hz (h0.out (.inl hq))
  · exact hz (h0.out (.inr (.inl hq)))
  · exact hz (h0.out (.inr (.inr hq)))
  · exact ⟨(heapGot_off h.body.at_.2.2 hq).1, (heapGot_off h.body.at_.2.2 hq).2.1⟩
  · exact h.body.blk_byte hq

/-- The function's other bytes are in none of the blocks `tk` that it holds beside `L`. -/
theorem LoneAt.apart (h : LoneAt rt S σ0 W cs K m0 σ bs m) (h0 : LonePre rt S σ0 R W cs K m0) (hL : bs.Perm (tk ++ L))
    (hq : AllocRd S R W m0 L q) : ¬ InBlks tk q := by
  rintro ⟨b, hb, hin⟩
  have hbs : b ∈ bs := hL.mem_iff.mpr (List.mem_append_left _ hb)
  have hz : ¬ Zone σ0 cs m0 q → False := fun hz ↦ hz (h.body.zone q ⟨b, hbs, hin⟩)
  rcases hq with hq | hq | hq | hq | ⟨b', hb', hin'⟩
  · exact hz (h0.out (.inl hq)).2
  · exact hz (h0.out (.inr (.inl hq))).2
  · exact hz (h0.out (.inr (.inr hq))).2
  · exact (heapGot_off h.body.at_.2.2 hq).2.2 b (h.body.mem_live hbs) hin
  · have hp : (bs ++ K).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
      (h.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp h.body.at_.2.1.2.1
    have hp : (tk ++ L).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
      (hL.pairwise_iff fun {_ _} h ↦ Or.symm h).mp (List.pairwise_append.mp hp).1
    have nw : ∀ b ∈ bs, NoWrap b.1 b.2 := fun b hb ↦ (h.body.at_.2.1.2.2 b (h.body.mem_live hb)).2.1
    exact not_inRange_of_apart (nw b hbs) (nw b' (hL.mem_iff.mpr (List.mem_append_right _ hb')))
      ((List.pairwise_append.mp hp).2.2 b hb b' hb') hin hin'

/-- **A segment** keeps such a state. -/
theorem LoneAt.ran (h : LoneAt rt S σ0 W cs K m0 σ bs m) (h0 : LonePre rt S σ0 R W cs K m0) (hr : Ran S W m0 bs m.dmem m'.dmem) :
    LoneAt rt S σ0 W cs K m0 σ bs m' :=
  ⟨h.body.write h0.wr hr.2 hr.1 fun _ hp ↦ hp.elim (fun h ↦ .inl (.inl h)) fun hp ↦ hp.elim (fun h ↦ .inl (.inr h)) .inr, h.live⟩

/-- The runtime's precondition at a call. -/
theorem LoneAt.pre {st : MachineState} (h : LoneAt rt S σ0 W cs K m0 σ bs st.data) (h0 : LonePre rt S σ0 R W cs K m0)
    (hc : HeapCall rt S S' m0 st) : RtPre rt S' σ st.data :=
  ⟨hc.stack, h.body.at_.1, h.body.at_.2.1, fun q hq ↦ (h.rd h0 (.inr (.inr (.inl (hc.sub q hq))))).2, h.body.at_.2.2,
    fun l hl i hi hq ↦ h0.rt.2.2.2.2.2 l hl i hi (hc.sub _ hq)⟩

/-- **A call of the runtime** that takes the blocks `tk` and gives `gv`. -/
theorem LoneAt.call {st : MachineState} (h : LoneAt rt S σ0 W cs K m0 σ bs st.data) (hc : HeapCall rt S S' m0 st)
    (e : Eff rt S' σ σ' G tk gv st.data m') (hl : ∀ R, σ.live.Perm (tk ++ R) → σ'.live.Perm (gv ++ R)) (hL : bs.Perm (tk ++ L))
    (hG : ∀ p, G p → AllocWr S W m0 bs p) : LoneAt rt S σ0 W cs K m0 σ' (gv ++ L) m' := by
  refine ⟨h.body.call e hL fun p hp ↦ ?_, ?_⟩
  · rcases hp with hp | hp
    · exact (hG p hp).elim (fun h ↦ .inl (.inl h)) fun hp ↦ hp.elim (fun h ↦ .inl (.inr h)) .inr
    · exact .inl (.inr (hc.sub p (BarFix.toRet hp)))
  · have := h.live.trans (hL.append_right K)
    rw [List.append_assoc] at this
    have := hl _ this
    rwa [← List.append_assoc] at this

/-- **What the function knows at that call's return.** -/
theorem LoneAt.back {st st' : MachineState} (h : LoneAt rt S σ0 W cs K m0 σ bs st.data) (h0 : LonePre rt S σ0 R W cs K m0)
    (e : Eff rt S' σ σ' G tk gv st.data st'.data) (hL : bs.Perm (tk ++ L)) (hG : ∀ p, G p → X p)
    (hpc : st'.pc = retOf st.data) (hsp : rspOf st'.data = rspOf st.data + 8#64) : CallBack S S' R W m0 L X st st' := by
  have hrd : ∀ q, AllocRd S R W m0 L q → AllocRd S R W m0 bs q := fun q hq ↦
    hq.imp_right (Or.imp_right (Or.imp_right (Or.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, hL.mem_iff.mpr (List.mem_append_right _ hb), h⟩)))
  refine ⟨hpc, hsp, e.post.1.1, e.df, fun q hq hs hx ↦ e.post.2.2.2.1 q ?_, fun q hq hm ↦ e.post.1.2 q ?_ hm⟩
  · rintro (h' | h' | (h' | h') | h')
    · exact (h.rd h0 (hrd q hq)).2 h'
    · exact hs h'
    · exact hx (hG q h')
    · exact h.apart h0 hL hq h'
    · exact not_isNone_of_isSome (h.rd h0 (hrd q hq)).1 h'
  · rintro (h' | h')
    · exact (h.rd h0 (hrd q hq)).2 h'
    · exact h.apart h0 hL hq h'

/-- **A block that the function was handed.** -/
theorem LoneAt.block (h : LoneAt rt S σ0 W cs K m0 σ ((p, n) :: L) m) (h0 : LonePre rt S σ0 R W cs K m0) :
    NewBlock S R W m0 L m.dmem p n := by
  have hl := h.body.mem_live List.mem_cons_self
  obtain ⟨h1, h2, h3, h6, h4, h5⟩ := h.body.at_.2.1.2.2 (p, n) hl
  refine ⟨h3, h4, h1, h2, h5, fun q hq hr ↦ h.apart (tk := [(p, n)]) h0 (.refl _) hr ⟨_, List.mem_singleton_self _, hq⟩, h6, fun q hq hh ↦ ?_,
    h.body.at_.2.2.2.1 _ hl⟩
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact not_isNone_of_isSome (h1 i hi) (h.body.hole _ hh (h0.hole _ hh))

/-- The runtime's GOT slots as the function reads them. -/
theorem LonePre.seen (h : LonePre rt S σ0 R W cs K m0) : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" →
    WordAt m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
      ∀ q, InRange (gotAddr l) 8 q → ¬ scratchRet m0 S q := fun l hl _ ↦
  ⟨(h.rt.2.2.2.2.1.1 l hl).1, (h.rt.2.2.2.2.1.1 l hl).2.1, fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact h.rt.2.2.2.2.2 l hl i hi⟩

/-- The function's blocks at the entry. -/
theorem LonePre.held (h : LonePre rt S σ0 R W cs K m0) : HeldOk S R W m0 cs := by
  have hs := h.start
  have hl := fun b (hb : b ∈ cs) ↦ hs.body.at_.2.1.2.2 b (hs.body.mem_live hb)
  refine ⟨fun b hb ↦ ⟨(hl b hb).2.2.1, (hl b hb).2.2.2.2.1, (hl b hb).1, (hl b hb).2.1, (hl b hb).2.2.2.2.2, fun q hq hr ↦
    hs.apart (tk := cs) (L := []) h (by rw [List.append_nil]) hr ⟨b, hb, hq⟩⟩, fun b hb b' hb' hne ↦ ?_⟩
  have hp : (cs ++ K).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (h.live.pairwise_iff fun {_ _} h ↦ Or.symm h).mp h.rt.2.2.1.2.1
  exact pairwise_symm (fun _ _ h ↦ Or.symm h) (List.pairwise_append.mp hp).1 b hb b' hb' hne

/-- **The runtime's postcondition at the function's return**, where the word of the return address is as at the entry: its blocks `cs` may be
unmapped. -/
theorem LoneAt.post (h : LoneAt rt S σ0 W cs K m0 σ bs m) (h0 : LonePre rt S σ0 R W cs K m0)
    (hret : ∀ i < 8, m.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i))
    (hr : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) :
    RtPostRel rt S σ0 σ (fun p ↦ W p ∨ InBlks cs p) (InBlks cs) m0 m := by
  refine ⟨⟨hr, fun p hp hm ↦ h.body.kept p (fun hz ↦ ?_) hm⟩, h.body.at_.1, h.body.at_.2.1, fun p hp ↦ ?_, fun p hp ↦ ?_, h.body.at_.2.2,
    h.body.thr⟩
  · rcases hz with h' | h' | h'
    · exact hp (.inl h')
    · exact not_isNone_of_isSome hm h'
    · exact hp (.inr h')
  · by_cases hs : scratchRet m0 S p
    · have h1 := h0.rt.1.1
      have h2 := h0.rt.1.2.1
      have h3 := (scratchRet_iff h1 h2).mp hs
      have h4 : ¬ ((rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) := fun h ↦
        hp (.inr (.inl ((scratch_iff h1).mpr (by omega))))
      have e : p = rspOf m0 + BitVec.ofNat 64 (p.toNat - (rspOf m0).toNat) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by omega)]
        omega)
      rw [e]
      exact hret _ (by omega)
    · refine h.body.same p fun h' ↦ hp ?_
      rcases h' with (h' | h' | h') | h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr h'))
      · exact .inr (.inr (.inl (.inr h')))
      · exact .inr (.inr (.inl (.inl h')))
      · exact absurd h' hs
  · exact (h.body.own p hp).imp id fun h' ↦ h'.imp id .inr

/-- **Its blocks at the return** were handed out. -/
theorem LoneAt.handed (h : LoneAt rt S σ0 W cs K m0 σ bs m) (h0 : LonePre rt S σ0 R W cs K m0) {b : Blk} (hb : b ∈ bs) :
    Handed S σ0 σ (InBlks cs) m0 m b.1 b.2 := by
  have hl := h.body.at_.2.1.2.2 b (h.body.mem_live hb)
  refine ⟨hl.1, hl.2.1, fun i hi ↦ ?_⟩
  have hz := h.body.zone _ ⟨b, hb, inRange_at hl.2.1 hi⟩
  exact ⟨hz, h.body.at_.2.1.1 b (h.body.mem_live hb) i hi, fun hs ↦ zone_off_stack h0.rt h0.off hs hz⟩

/-- A call that hands out nothing and takes nothing. -/
theorem eff_quiet (h : RtPost rt S σ σ' NoG m m') (hl : σ'.live = σ.live) (hh : HoleKept m m') (hd : m'.df = false) :
    Eff rt S σ σ' NoG [] [] m m' :=
  ⟨rtPost_mono h (fun _ h ↦ h.elim) fun _ h ↦ h.elim, fun q hq ↦ (h.2.2.2.2.1 q hq).imp id fun h ↦ h.elim .inl fun h ↦ h.elim,
    fun _ hR ↦ ⟨[], hl ▸ hR⟩, fun _ hb ↦ (nomatch hb), hh, hd, fun _ hb ↦ .inl (hl ▸ hb)⟩

/-- `posix_memalign` that hands out a block. -/
theorem eff_memalign (h : RtPost rt S σ σ' G m m') (hn : NoGift σ σ' m) (hH : Handed S σ σ' NoG m m' p n)
    (hl : σ'.live = (p, n) :: σ.live) (hh : HoleKept m m') (hd : m'.df = false) : Eff rt S σ σ' G [] [(p, n)] m m' := by
  have hz : ∀ q, InRange p n q → Zone σ [] m q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hH.2.2 i hi).1.imp id fun h ↦ h.elim .inl fun h ↦ h.elim
  refine ⟨rtPost_mono h (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun q hq ↦ (hn q hq).imp id .inl, fun R hR ↦ ⟨[], hl ▸ hR.cons _⟩,
    fun b hb q hq ↦ ?_, hh, hd, fun b hb ↦ ?_⟩
  · rw [List.mem_singleton] at hb
    subst hb
    exact hz q hq
  · rw [hl] at hb
    refine (List.mem_cons.mp hb).symm.imp id fun hb q hq ↦ ?_
    subst hb
    exact hz q hq

end

section
variable [Host] {rt : Runtime} {S k : Nat} {tb : BitVec 64} {σ0 σ : RtState} {R W : BitVec 64 → Prop} {cs K bs : List Blk}
  {m0 : MachineData} {st : MachineState} {Mid : List Blk → DataMem → Prop} {stop : MachineState → Prop}
  {End G : List Blk → MachineState → Prop}

/-- **A call of the walk, on the C library's contracts.** -/
theorem AllocCall.lone (L : LoneLib rt tb) (h0 : LonePre rt S σ0 R W cs K m0) (h : LoneAt rt S σ0 W cs K m0 σ bs st.data)
    (hc : AllocCall rt S tb R W m0 bs st G) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' bs', LoneAt rt S σ0 W cs K m0 σ' bs' st'.data ∧ G bs' st') st := by
  -- The two results of `malloc` and `calloc`.
  have given : ∀ {S' n : Nat} {σ' : RtState} {A : BitVec 64 → Prop} {st' : MachineState}, HeapCall rt S S' m0 st →
      Allocated rt S' σ σ' st.data st'.data (reg st'.data .rax) n A Host.refuses → st'.data.df = false → st'.pc = retOf st.data →
      rspOf st'.data = rspOf st.data + 8#64 → CallBack S S' R W m0 bs (fun _ ↦ False) st st' ∧ ∃ bs',
        LoneAt rt S σ0 W cs K m0 σ' bs' st'.data ∧ (reg st'.data .rax = 0 ∧ bs' = bs ∨
          NewBlock S R W m0 bs st'.data.dmem (reg st'.data .rax) n ∧ A (reg st'.data .rax) ∧ bs' = (reg st'.data .rax, n) :: bs) := by
    intro S' n σ' A st' hat ha hd hpc hsp
    have e := Eff.of_allocated ha hd
    refine ⟨h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h) hpc hsp, ?_⟩
    have hl : ∀ R, σ.live.Perm ([] ++ R) →
        σ'.live.Perm ((if reg st'.data .rax = 0 then [] else [(reg st'.data .rax, n)]) ++ R) := fun R hR ↦ by
      rcases ha.2.1 with ⟨h1, h2⟩ | ⟨h1, -, -, h2⟩
      · rw [ite_eq_left h1, h2]
        exact hR
      · rw [ite_eq_right h1, h2]
        exact hR.cons _
    have hn := h.call hat e hl (.refl _) fun _ h ↦ h.elim
    rcases ha.2.1 with ⟨h1, -⟩ | ⟨h1, -, h2, -⟩
    · rw [ite_eq_left h1] at hn
      exact ⟨_, hn, .inl ⟨h1, rfl⟩⟩
    · rw [ite_eq_right h1] at hn
      exact ⟨_, hn, .inr ⟨hn.block h0, h2, rfl⟩⟩
  have live : ∀ {b : Blk}, b ∈ bs → bs.Perm ([b] ++ bs.erase b) := fun hb ↦ List.perm_cons_erase hb
  cases hc with
  | pause hn => exact .done _ ⟨σ, bs, h, hn _ fun _ _ ↦ rfl⟩
  | @tls S' hat hpc idx nw hn =>
    have hp := h.pre h0 hat
    have F := L.tls.up hat.budget
    obtain ⟨m, pc⟩ := st
    change pc = _ at hpc
    subst hpc
    refine Eventually.bindR (L.plt m (hp.2.2.2.2.1.1 _ (by simp [runtimeSyms])).1) fun s e ↦ ?_
    subst e
    refine (F σ m ⟨hp, fun j hj ↦ (h.rd h0 (.inl (idx _ (inRange_at nw hj)))).1, nw, hat.df⟩).monoR
      fun st' ⟨h1, h2, ⟨σ', h3, h4, h5, h6⟩, h7⟩ ↦ ?_
    have e := eff_quiet h3 h4 h6 h7
    exact ⟨σ', bs, h.call hat e (fun _ hR ↦ h4 ▸ hR) (.refl _) fun _ h ↦ h.elim,
      hn st' (h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h) h1 h2) h5⟩
  | @cxa S' hat hpc hdso hn =>
    refine (call_at (L.cxa.up hat.budget σ) hpc ⟨h.pre h0 hat, hat.df, hdso⟩).monoR fun st' ⟨h1, h2, ⟨σ', h3, h4, h6⟩, h7⟩ ↦ ?_
    have e := eff_quiet h3 h4 h6 h7
    exact ⟨σ', bs, h.call hat e (fun _ hR ↦ h4 ▸ hR) (.refl _) fun _ h ↦ h.elim,
      hn st' (h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h) h1 h2)⟩
  | @malloc S' hat hpc hpos hn =>
    refine (call_at (L.malloc.up hat.budget σ) hpc ⟨h.pre h0 hat, hpos, hat.df⟩).monoR fun st' ⟨h1, h2, ⟨σ', h3⟩, h4⟩ ↦ ?_
    obtain ⟨hb, bs', hs, hr⟩ := given hat h3 h4 h1 h2
    exact ⟨σ', bs', hs, hn st' bs' hb hr⟩
  | @calloc S' hat hpc hpos hn =>
    refine (call_at (L.calloc.up hat.budget σ) hpc ⟨h.pre h0 hat, hpos, hat.df⟩).monoR fun st' ⟨h1, h2, ⟨σ', h3, h5⟩, h4⟩ ↦ ?_
    obtain ⟨hb, bs', hs, hr⟩ := given hat h3 h4 h1 h2
    exact ⟨σ', bs', hs, hn st' bs' ⟨hb, hr.imp_right fun ⟨a, b, c⟩ ↦ ⟨a, b, (h5 a.ne).2, c⟩⟩⟩
  | @memalign S' hat hpc hal hpos nw out hn =>
    have hout : ∀ i < 8, AllocWr S W m0 bs (reg st.data .rdi + BitVec.ofNat 64 i) ∧
        ¬ scratchRet st.data S' (reg st.data .rdi + BitVec.ofNat 64 i) := fun i hi ↦ out _ (inRange_at nw hi)
    have hrd : ∀ i < 8, (st.data.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 i)).isSome ∧
        ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 i) := fun i hi ↦
      h.rd h0 (.inr ((hout i hi).1.imp_right (Or.imp_right .inr)))
    refine (call_at (L.memalign.up hat.budget σ) hpc ⟨⟨h.pre h0 hat, hal, fun i hi ↦ (hrd i hi).1, nw,
      fun i hi ↦ ⟨(hrd i hi).2, (hout i hi).2⟩, fun l hl i hi hin ↦ ?_, hpos⟩, hat.df⟩).monoR
        fun st' ⟨h1, h2, ⟨σ', h3, h5⟩, h4⟩ ↦ ?_
    · rcases (out _ hin).1 with h' | h' | ⟨b, hb, h'⟩
      · exact h0.got l hl i hi h'
      · exact h0.rt.2.2.2.2.2 l hl i hi h'
      · exact h.body.at_.2.2.2.1 b (h.body.mem_live hb) l hl i hi h'
    · rcases h3 with ⟨a1, q, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3⟩
      · have e := eff_memalign a2 a3 a5 a7 h5 h4
        have hs := h.call (tk := []) hat e (fun _ hR ↦ a7 ▸ hR.cons _) (.refl _) fun p hp ↦ (out p hp).1
        exact ⟨σ', _, hs, hn st' _ (h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h) h1 h2)
          (.inr ⟨a1, q, a4, hs.block h0, a6, rfl⟩)⟩
      · have e := eff_quiet a2 a3 h5 h4
        exact ⟨σ', bs, h.call hat e (fun _ hR ↦ a3 ▸ hR) (.refl _) fun _ h ↦ h.elim,
          hn st' bs (h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h.elim) h1 h2) (.inl ⟨a1, rfl⟩)⟩
  | @free S' hat hpc b hb harg hn =>
    have hlb := h.body.mem_live hb
    have hm := h.body.at_.2.1.2.2 b hlb
    have hne : reg st.data .rdi ≠ 0 := harg ▸ hm.2.2.1
    refine (call_at (L.free.up hat.budget σ b.2) hpc ⟨⟨h.pre h0 hat, .inr ⟨harg ▸ hlb, harg ▸ hm.1, harg ▸ hm.2.1,
      fun i hi hs ↦ ?_⟩⟩, hat.df⟩).monoR fun st' ⟨h1, h2, h3, h4⟩ ↦ ?_
    · refine (h0.out (R := R) (.inr (.inr (hat.sub _ hs)))).2 (h.body.zone _ ⟨b, hb, ?_⟩)
      rw [harg]
      exact inRange_at hm.2.1 hi
    · obtain ⟨σ', hcs, hh⟩ := h3
      rcases hcs with ⟨h', -⟩ | ⟨-, hp, hl⟩
      · exact absurd h' hne
      rw [harg] at hp hl
      have e : Eff rt S' σ σ' NoG [b] [] st.data st'.data :=
        ⟨rtPost_mono hp (fun _ h ↦ .inr (inBlks_single.mpr h)) fun _ h ↦ inBlks_single.mpr h,
          fun q hq ↦ (hp.2.2.2.2.1 q hq).imp id fun h ↦ h.imp id inBlks_single.mpr, fun R hR ↦ ⟨[], by
            rw [hl]
            have := hR.erase b
            rwa [List.singleton_append, List.erase_cons_head] at this⟩, fun _ hb ↦ (nomatch hb), hh, h4,
          fun _ hb ↦ .inl (List.mem_of_mem_erase (hl ▸ hb))⟩
      exact ⟨σ', bs.erase b, h.call (gv := []) hat e (fun R hR ↦ by
          rw [hl]
          have := hR.erase b
          rwa [List.singleton_append, List.erase_cons_head] at this) (live hb) fun _ h ↦ h.elim,
        hn st' (h.back h0 e (live hb) (fun _ h ↦ h) h1 h2)⟩
  | @realloc S' hat hpc b hb harg hpos hn =>
    obtain ⟨a, n0⟩ := b
    have harg : reg st.data .rdi = a := harg
    subst harg
    have hlb := h.body.mem_live hb
    have hm := h.body.at_.2.1.2.2 _ hlb
    refine (call_at (L.realloc.up hat.budget σ n0) hpc ⟨h.pre h0 hat, hlb, hm.1, hm.2.1, fun i hi hs ↦ ?_, hpos, hat.df⟩).monoR
      fun st' ⟨h1, h2, ⟨σ', hcs, hh⟩, h4⟩ ↦ ?_
    · exact (h0.out (R := R) (.inr (.inr (hat.sub _ hs)))).2 (h.body.zone _ ⟨_, hb, inRange_at hm.2.1 hi⟩)
    · rcases hcs with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
      · have e := eff_quiet a2 a3 hh h4
        exact ⟨σ', bs, h.call hat e (fun _ hR ↦ a3 ▸ hR) (.refl _) fun _ h ↦ h.elim,
          hn st' bs (.inl ⟨a1, h.back (tk := []) h0 e (.refl _) (fun _ h ↦ h) h1 h2, rfl⟩)⟩
      · have e := Eff.of_realloc hh h4 (.inr ⟨a1, a2, a3, a6⟩)
        rw [ite_eq_right a1] at e
        have hs := h.call hat e (fun R hR ↦ by
          rw [a6]
          have := hR.erase (reg st.data .rdi, n0)
          rw [List.singleton_append, List.erase_cons_head] at this
          exact this.cons _) (live hb) fun _ h ↦ h.elim
        exact ⟨σ', _, hs, hn st' _ (.inr ⟨h.back h0 e (live hb) (fun _ h ↦ h) h1 h2, hs.block h0, a4, a5, rfl⟩)⟩

/-- **The walk of an allocating function as a run of the program**: to a stop, or to its end. -/
theorem AllocGo.lone (L : LoneLib rt tb) (h0 : LonePre rt S σ0 R W cs K m0) : ∀ (k : Nat) (bs : List Blk) (σ : RtState)
    (st : MachineState), LoneAt rt S σ0 W cs K m0 σ bs st.data → AllocGo rt S tb R W m0 Mid stop End k bs st →
      Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ ∃ σ' bs', LoneAt rt S σ0 W cs K m0 σ' bs' st'.data ∧ End bs' st') st
  | 0, bs, σ, st, h, hg => by
    rw [AllocGo] at hg
    exact (L.quiet (run_data hg (.of_inv h.body.at_.1 fun q hq ↦ (h.rd h0 (hq.elim id (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))))).2))).monoR fun st1 h1 ↦ h1.imp_right fun ⟨hr, he⟩ ↦ ⟨σ, bs, h.ran h0 hr, he⟩
  | k + 1, bs, σ, st, h, hg => by
    rw [AllocGo] at hg
    refine (L.quiet (run_data hg (.of_inv h.body.at_.1 fun q hq ↦ (h.rd h0 (hq.elim id (fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inr (.inr (.inr h)))))).2))).bindR fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨hr, hc⟩
    · exact .done _ (.inl h1)
    · exact (AllocCall.lone L h0 (h.ran h0 hr) hc).bindR fun st2 ⟨σ', bs', h2, h3⟩ ↦ AllocGo.lone L h0 k bs' σ' st2 h2 h3.2

end

end

end ProverAsm.Runtime
