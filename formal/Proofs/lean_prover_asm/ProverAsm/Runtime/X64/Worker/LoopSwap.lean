module

public import ProverAsm.Runtime.X64.Worker.LoopTurn
public meta import ProverAsm.Runtime.X64.Worker.LoopWalks
import all Kraken.X64.Semantics

/-!
# The wait loop's writes of shared words

The turns whose access may write: the two swaps of `parked` (`turn_parked`), the count of the `Thread` (`turn_inc`,
`turn_dec`), its parker (`turn_token`, `turn_take`), the word `entry` by which the worker joins a dispatch
(`turn_join`), and `exited` (`turn_exit`).
-/

namespace ProverAsm.Runtime.Worker.Loop

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Closure12 (code jumpTargets)
open ProverAsm.Runtime.Worker.Main (ult64 or_eval mul64)

set_option Elab.async false

sym_walk w83 := run code jumpTargets stops 84 (st 83)
sym_walk w86 := run code jumpTargets stops 87 (st 86)
sym_walk w89 := run code jumpTargets stops 90 (st 89)
sym_walk w154 := run code jumpTargets stops 155 (st 154)
sym_walk w201 := run code jumpTargets stops 202 (st 201)
sym_walk w205 := run code jumpTargets stops 206 (st 205)

@[expose] public section

/-- What an executor's step at the cut `i` must be: some state, that keeps the cut's registers, and `f` of it. -/
def stepOk (S0 : SState) (i n : Nat) (x : Sym) (f : SState → Bool) (o : Option (SState × Sym × Nat)) : Bool :=
  match o with
  | some (S', y, n') => holds S0 S' i && y == x && n' == n && f S'
  | none => false

/-- The state at a swap of `parked`. -/
def parkS (i : Nat) : SState :=
  init [1] (cutRegs i) [] [] [(.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 1) (.lit 8)), 0, -16)]

/-- The address of `parked`, as the code computes it. -/
def parkA : Sym := .bin .add .W64 (.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 1) (.lit 8))) (.lit 16)

end

public section

theorem stepOk_iff {S0 : SState} {i n : Nat} {x : Sym} {f : SState → Bool} {o : Option (SState × Sym × Nat)}
    (h : stepOk S0 i n x f o = true) : ∃ S', o = some (S', x, n) ∧ holds S0 S' i = true ∧ f S' = true := by
  unfold stepOk at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, rfl⟩, rfl⟩, h4⟩ := h
    exact ⟨_, rfl, h1, h4⟩
  · cases h

/-- The two states after a `lock cmpxchg`, at the cut `i`. -/
theorem cx_iff {S0 : SState} {i n : Nat} {x : Sym} {f : SState → SState → SBool → Bool}
    {o : Option (SState × SState × SBool × Sym × Nat)}
    (h : (match o with
      | some (St, Sf, c, y, n') => holds S0 St i && holds S0 Sf i && y == x && n' == n && f St Sf c
      | none => false) = true) :
    ∃ St Sf c, o = some (St, Sf, c, x, n) ∧ holds S0 St i = true ∧ holds S0 Sf i = true ∧ f St Sf c = true := by
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, rfl⟩, rfl⟩, h4⟩ := h
    exact ⟨_, _, _, rfl, h1, h2, h4⟩
  · cases h

theorem ptr0 [Kraken.Labels] {m : MachineData} {a : BitVec 64 × Nat} {vars : Nat → BitVec 64} :
    ((Sym.ptr 0 0).eval (Env.ofMachine m [a] vars 0), a.2) = a := Prod.ext (BitVec.add_zero _) rfl

/-- Two shared words at different places of the list are different. -/
theorem LoopShares.ne [Kraken.Labels] {H : Hand Nat} {pool pk t : BitVec 64} (hS : LoopShares H pool pk t)
    {x y : Nat} (hxy : x < y) (hy : y < (shared pool pk t).length) :
    (shared pool pk t)[x]'(Nat.lt_trans hxy hy) ≠ (shared pool pk t)[y] := fun he ↦ by
  have h := List.pairwise_iff_getElem.mp hS.apart x y (Nat.lt_trans hxy hy) hy hxy
  rw [he] at h
  obtain ⟨-, h2, -⟩ := hS.wrap (List.getElem_mem hy)
  unfold Apart at h
  omega

section
variable [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {c c' : OneThread Nat} {m0 : MachineData}
  {T B k i nT : Nat} {tb pool pk t num arr : BitVec 64} {Post : OneThread Nat → Prop}

/-- The environment of one shared word is well formed. -/
theorem one_wf (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t)
    {vars : Nat → BitVec 64} : (Env.ofMachine c.st.data [a] vars 0).WFRo := by
  obtain ⟨hnw, -, -⟩ := hC.sh.wrap ha
  exact wfRo_split [a] [] rfl rfl (fun x hx ↦ by
    rw [List.append_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨fun j hj ↦ h.ok.know.mapped _ (hC.sh.atom _ ha _ (inRange_at hnw hj)), hnw⟩)
    (List.pairwise_singleton _ _) fun _ _ _ hr ↦ nomatch hr

/-- **One write of a shared word at a cut**, the executor's step at hand. -/
theorem one_at (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c) {a : BitVec 64 × Nat} (ha : a ∈ shared pool pk t)
    {vars : Nat → BitVec 64} {S0 S' : SState} {x : Sym}
    (hm0 : Match (Env.ofMachine c.st.data [a] vars 0) S0 c.st.data)
    (hst : AtomicAt Host.exe [(x.eval (Env.ofMachine c.st.data [a] vars 0), a.2)] c.st ∧ step1 Host.exe c.st fun s ↦
      Match (Env.ofMachine c.st.data [a] vars 0) S' s.data ∧ s.pc = Host.addrOf (k + i + 1))
    (hx : (x.eval (Env.ofMachine c.st.data [a] vars 0), a.2) = a) (hkeep : holds S0 S' i = true) {r : Nat}
    (hput : ∀ s : MachineState, Match (Env.ofMachine c.st.data [a] vars 0) S' s.data →
      SameOutside c.st.data.dmem s.data.dmem (InRange a.1 a.2) → Kept c.st.data.dmem s.data.dmem →
      LoopKnow H t r c.aux s.data.dmem ∧ H.guar c.st.data.dmem s.data.dmem)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M (LoopKnow H t r) c' → c'.st.pc = Host.addrOf (k + (i + 1)) →
      Body m0 tb pool t num arr nT i c'.st.data → Runs rt Pk T tb H I Any Post c') :
    Turn rt Pk T tb H I Any Post c := by
  rw [hx] at hst
  refine atom_at hC.set hC.sh hC.stk hC.rng h ha (outs := [(S', true)]) (cond := fun _ ↦ True) hm0 hst.1
    (step1_mono hst.2 fun s hs ↦ ⟨⟨_, List.mem_singleton_self _, hs.1, trivial⟩, hs.2⟩)
    (by rw [List.all_cons, List.all_nil, Bool.and_true]; exact hkeep) (r := r)
    (fun o ho _ s hm' hso hk ↦ ?_) fun o ho _ s c' _ hc' hpc _ _ hb ↦ cont c' hc' hpc hb
  obtain rfl := List.mem_singleton.mp ho
  exact hput s hm' hso hk

/-- `parked` or the parker changed: neither the count nor a word of the pool. -/
theorem plain_put (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) {a : BitVec 64 × Nat}
    (ha : a ∈ shared pool pk t) (h8 : a.2 ≠ 8) {r x : Nat} {d d' : DataMem} (h : LoopKnow H t r x d)
    (hso : SameOutside d d' (InRange a.1 a.2)) (hk : Kept d d') : LoopKnow H t r x d' ∧ H.guar d d' :=
  ⟨hC.sh.know_put ha (fun he ↦ h8 (by rw [he])) h hso hk,
    hC.sh.guar_put ha hso (fun he ↦ absurd (by rw [he]) h8) (fun he ↦ absurd (by rw [he]) h8)
      (fun he ↦ absurd (by rw [he]) h8) fun he ↦ absurd (by rw [he]) h8⟩

/-- A cut that asks no more than another. -/
theorem Body.sub {j : Nat} {m : MachineData} (h : Body m0 tb pool t num arr nT i m)
    (h1 : ∀ p ∈ cutRegs j, p ∈ cutRegs i) (h2 : ∀ w ∈ cutWords j, w ∈ cutWords i) :
    Body m0 tb pool t num arr nT j m := by
  refine ⟨h.rsp, fun p hp ↦ h.regs p ?_, fun w hw ↦ h.words w (h2 w hw)⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (h1 p hp)

/-- **The two swaps of the worker's own `parked`**: it sets the byte before it reads the generation again, and clears it
after its sleep. -/
theorem turn_parked (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k i c) (hi : i = 75 ∨ i = 102) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  have hst : stepOk (parkS i) i 1 parkA (fun _ ↦ true) (xchgAt code i (parkS i)) = true := by
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨S', h1, h2, -⟩ := stepOk_iff hst
  have hA : arr + num * 3#64 * 8#64 = pk + BitVec.ofInt 64 (-16) := by
    rw [hC.parked, BitVec.mul_assoc, show 3#64 * 8#64 = 24#64 from rfl, BitVec.add_assoc (arr + num * 24#64),
      show 16#64 + BitVec.ofInt 64 (-16) = 0#64 from by decide, BitVec.add_zero]
  have hv : ∀ m : MachineData, (Sym.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 1) (.lit 8))).eval
      (Env.ofMachine m [(pk, 1)] (gh num arr nT) 0) = pk + BitVec.ofInt 64 (-16) := fun m ↦ by
    rw [add64, mul64]
    exact hA
  have hm0 : Match (Env.ofMachine c.st.data [(pk, 1)] (gh num arr nT) 0) (parkS i) c.st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ (allOf_of fun p hp ↦ ?_) trivial (bounds := []) trivial ⟨hv _, trivial⟩
    refine (h.body.regs p (List.mem_append_right _ hp)).trans ?_
    rcases hi with rfl | rfl <;>
      (simp only [cutRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
       rcases hp with rfl | rfl <;> rfl)
  refine one_at hC h mem_parked hm0 (xchg_step hC.code h1 (one_wf hC h mem_parked) hm0 h.pc) (Prod.ext ?_ rfl) h2
    (r := refs i) (fun s _ hso hk ↦ plain_put hC mem_parked (show (1 : Nat) ≠ 8 by decide) h.ok.know hso hk)
    fun c1 hc1 hpc hb ↦ ?_
  · show parkA.eval _ = pk
    rw [parkA, add64, hv]
    show pk + BitVec.ofInt 64 (-16) + 16#64 = pk
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  · rcases hi with rfl | rfl
    · exact to_cut (j := 76) (by decide) hc1 hpc (hb.sub (by simp [cutRegs]) (by simp [cutWords])) (by decide)
    · exact to_cut (j := 103) (by decide) hc1 hpc (hb.sub (by simp [cutRegs]) (by simp [cutWords])) (by decide)

/-- The `Thread`'s address plus 16, in R12, less `16`. -/
theorem r12_eq {v : Int} (h : Body m0 tb pool t num arr nT i c.st.data) (hr : (Reg64.r12, Sym.ptr 5 v) ∈ cutRegs i) :
    reg c.st.data .r12 = t + 16#64 + BitVec.ofInt 64 v := h.regs _ (List.mem_append_right _ hr)

omit [Host] in
/-- The count of the `Thread` changed by one. -/
theorem count_put {r r' x n n' : Nat} {d d' : DataMem}
    (h : LoopKnow H t r x d) (hw : WordAt d t 8 n) (hw' : WordAt d' t 8 n') (hn : x + r = n → n' = x + r')
    (hso : SameOutside d d' (InRange t 8)) : LoopKnow H t r' x d' := by
  refine ⟨h.le, ?_, fun q hq ↦ ?_⟩
  · have h1 : x + r = n := h.count.2.symm.trans hw.2
    exact hn h1 ▸ hw'
  · by_cases hi : InRange t 8 q
    · have := hw'.1 (q - t).toNat hi
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    · rw [hso q hi]
      exact h.mapped q hq

theorem count_guar (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B) {d d' : DataMem}
    (hso : SameOutside d d' (InRange t 8)) : H.guar d d' :=
  hC.sh.guar_put (a := (t, 8)) (by simp [shared]) hso
    (fun h ↦ absurd h.symm (hC.sh.ne (x := 0) (y := 2) (by decide) (by simp [shared])))
    (fun h ↦ absurd h (hC.sh.ne (x := 2) (y := 4) (by decide) (by simp [shared])))
    (fun h ↦ absurd h (hC.sh.ne (x := 2) (y := 5) (by decide) (by simp [shared])))
    fun h ↦ absurd h (hC.sh.ne (x := 2) (y := 6) (by decide) (by simp [shared]))

/-- **The count of the `Thread` goes up** before the worker sleeps: it does not overflow. -/
theorem turn_inc (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 83 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  have ht : ∀ q, InRange t 8 q → H.atom q ∧ GotApart q 1 := fun q hq ↦
    ⟨hC.sh.atom (t, 8) (by simp [shared]) q hq, hC.sh.got (t, 8) (by simp [shared]) q hq⟩
  refine h.ok.countT hC.set hC.code (i := 83) (r := .r12) (off := 16) (inc := true) (by decide +kernel) h.pc
    ((r12_eq (v := 0) h.body (by simp [cutRegs])).trans (BitVec.add_zero _)) hC.sh.align.2.1 (fun q hq ↦ (ht q hq).1)
    (fun q hq ↦ (ht q hq).2) (hC.sh.stable (r := 3))
    (fun x d hk ↦ ⟨x + 2, hk.count, by have := hk.le; omega, nofun⟩)
    (fun x d d' n hk hw hw' hso ↦ count_put hk hw hw' (fun he ↦ by
      show n + 1 = x + 3
      have : x + 2 = n := he
      omega) hso) (fun d d' hso ↦ count_guar hC hso) fun c1 hc1 hnx hz hsf ↦ ?_
  have hb : Body m0 tb pool t num arr nT 83 c1.st.data :=
    h.body.next hC.stk hC.rng (fun r _ ↦ hnx.regs r (List.not_mem_nil)) hnx.mem
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 84) (j := 0) hc1 hnx.pc hb w83 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have hc : (!(c1.st.data.status.sf == c1.st.data.status.of) || c1.st.data.status.zf) = true := hh.2.1.1
    rw [hz, hsf, beq_self_eq_true] at hc
    cases hc
  · exact to_cut (j := 86) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)

/-- **The count goes down** after the sleep: the `Thread` stays, `drop_slow` is not called. -/
theorem turn_dec (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 89 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  have ht : ∀ q, InRange t 8 q → H.atom q ∧ GotApart q 1 := fun q hq ↦
    ⟨hC.sh.atom (t, 8) (by simp [shared]) q hq, hC.sh.got (t, 8) (by simp [shared]) q hq⟩
  refine h.ok.countT hC.set hC.code (i := 89) (r := .r12) (off := 0) (inc := false) (by decide +kernel) h.pc
    ((r12_eq (v := -16) h.body (by simp [cutRegs])).trans ((BitVec.add_assoc ..).trans rfl)) hC.sh.align.2.1
    (fun q hq ↦ (ht q hq).1) (fun q hq ↦ (ht q hq).2) (hC.sh.stable (r := 2))
    (fun x d hk ↦ ⟨x + 3, hk.count, by have := hk.le; omega, fun _ ↦ by omega⟩)
    (fun x d d' n hk hw hw' hso ↦ count_put hk hw hw' (fun he ↦ by
      show n - 1 = x + 2
      have : x + 3 = n := he
      omega) hso) (fun d d' hso ↦ count_guar hC hso) fun c1 hc1 hnx hz _ ↦ ?_
  have hb : Body m0 tb pool t num arr nT 89 c1.st.data :=
    h.body.next hC.stk hC.rng (fun r _ ↦ hnx.regs r (List.not_mem_nil)) hnx.mem
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 90) (j := 0) hc1 hnx.pc hb w89 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact (num_dead hC hh.2.1.1).elim
  · exact to_cut (j := 102) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · have hc := hh.2.1.1
    have hc : (!c1.st.data.status.zf) = false := hc
    rw [hz] at hc
    cases hc

/-- **The worker takes its parker's token**, or finds none and sleeps. -/
theorem turn_token (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 86 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  obtain ⟨S', h1, h2, -⟩ := stepOk_iff
    (show stepOk (init [4] [(.r12, .ptr 0 (-40))]) 86 4 (.ptr 0 0) (fun _ ↦ true)
      (lockAt code 86 (init [4] [(.r12, .ptr 0 (-40))])) = true by decide +kernel)
  have hreg : reg c.st.data .r12 = t + 40#64 + BitVec.ofInt 64 (-40) :=
    (r12_eq (v := -16) h.body (by simp [cutRegs])).trans (add_off (by decide))
  have hm0 : Match (Env.ofMachine c.st.data [(t + 40#64, 4)] (fun _ ↦ 0) 0) (init [4] [(.r12, .ptr 0 (-40))])
      c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  refine one_at hC h mem_parker hm0 (lock_step hC.code h1 (one_wf hC h mem_parker) hm0 h.pc) ptr0 h2 (r := 3)
    (fun s _ hso hk ↦ plain_put hC mem_parker (show (4 : Nat) ≠ 8 by decide) h.ok.know hso hk) fun c1 hc1 hpc hb ↦ ?_
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 87) (j := 0) hc1 hpc hb w86 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact to_cut (j := 160) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · exact to_cut (j := 89) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)

/-- **The worker takes the token again after a sleep**, or sleeps again. -/
theorem turn_take (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 154 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  obtain ⟨St, Sf, cc, h1, h2, h3, -⟩ := cx_iff (S0 := init [4] [(.r13, .ptr 0 0)]) (i := 154) (n := 4) (x := .ptr 0 0)
    (f := fun _ _ _ ↦ true) (o := cmpxchgAt code 154 (init [4] [(.r13, .ptr 0 0)])) (by decide +kernel)
  have hreg : reg c.st.data .r13 = t + 40#64 + BitVec.ofInt 64 0 :=
    (h.body.regs (.r13, .ptr 5 24) (by simp [cutRegs])).trans (add_off (by decide))
  have hm0 : Match (Env.ofMachine c.st.data [(t + 40#64, 4)] (fun _ ↦ 0) 0) (init [4] [(.r13, .ptr 0 0)]) c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  have hst := cmpxchg_step hC.code h1 (one_wf hC h mem_parker) hm0 h.pc
  rw [ptr0] at hst
  refine atom_at hC.set hC.sh hC.stk hC.rng h mem_parker (outs := [(St, true), (Sf, false)]) (cond := fun _ ↦ True)
    hm0 hst.1 (step1_mono hst.2 fun s hs ↦ ⟨hs.1.elim (fun h ↦ ⟨(St, true), by simp, h.1, trivial⟩)
      fun h ↦ ⟨(Sf, false), by simp, h.1, trivial⟩, hs.2⟩)
    (by simp only [List.all_cons, List.all_nil, h2, h3, Bool.and_self]) (r := 3)
    (fun o _ _ s _ hso hk ↦ plain_put hC mem_parker (show (4 : Nat) ≠ 8 by decide) h.ok.know hso hk)
    fun o _ _ s c1 _ hc1 hpc _ _ hb ↦ ?_
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 155) (j := 0) hc1 hpc hb w154 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact to_cut (j := 89) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · exact to_cut (j := 160) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)

/-- **The worker joins a dispatch**: `entry` goes up by one, from a value whose top bit is clear, and the worker calls
`drain`; or it tries again, or finds the dispatch closed. -/
theorem turn_join (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 201 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  obtain ⟨hj1, hj2⟩ := h.join rfl
  obtain ⟨St, Sf, cc, h1, h2, h3, h4⟩ := cx_iff (S0 := init [8] [(.r14, .ptr 0 (-256))]) (i := 201) (n := 8)
    (x := .ptr 0 0) (f := fun St Sf cc ↦ St.mem == [⟨0, 0, 8, .reg .rcx⟩] && Sf.mem == [] &&
      cc == .cmp .eq .W64 (.reg .rax) (.load 0 0 8))
    (o := cmpxchgAt code 201 (init [8] [(.r14, .ptr 0 (-256))])) (by decide +kernel)
  simp only [Bool.and_eq_true, beq_iff_eq] at h4
  obtain ⟨⟨h4, h5⟩, rfl⟩ := h4
  have hreg : reg c.st.data .r14 = pool + 256#64 + BitVec.ofInt 64 (-256) :=
    (r14_eq h.body).trans ((BitVec.add_zero _).symm.trans ((BitVec.add_zero _).symm.trans (add_off (by decide))))
  have hm0 : Match (Env.ofMachine c.st.data [(pool + 256#64, 8)] (fun _ ↦ 0) 0) (init [8] [(.r14, .ptr 0 (-256))])
      c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  have hwf := one_wf hC h mem_entry (vars := fun _ ↦ 0)
  have hst := cmpxchg_step hC.code h1 hwf hm0 h.pc
  rw [ptr0] at hst
  have hne : (pool + 256#64, 8) ≠ (t, 8) := fun he ↦
    absurd he.symm (hC.sh.ne (x := 2) (y := 4) (by decide) (by simp [shared]))
  refine atom_at hC.set hC.sh hC.stk hC.rng h mem_entry (outs := [(St, true), (Sf, false)])
    (cond := fun b ↦ (SBool.cmp .eq .W64 (.reg .rax) (.load 0 0 8)).eval
      (Env.ofMachine c.st.data [(pool + 256#64, 8)] (fun _ ↦ 0) 0) = b)
    hm0 hst.1 (step1_mono hst.2 fun s hs ↦ ⟨hs.1.elim (fun h ↦ ⟨(St, true), by simp, h.1, h.2⟩)
      fun h ↦ ⟨(Sf, false), by simp, h.1, h.2⟩, hs.2⟩)
    (by simp only [List.all_cons, List.all_nil, h2, h3, Bool.and_self]) (r := 2)
    (fun o ho hcc s hm' hso hk ↦ ⟨hC.sh.know_put mem_entry hne h.ok.know hso hk, hC.sh.guar_put mem_entry hso
      (fun he ↦ absurd he.symm (hC.sh.ne (x := 0) (y := 4) (by decide) (by simp [shared]))) (fun _ v hw ↦ ?_)
      (fun he ↦ absurd he (hC.sh.ne (x := 4) (y := 5) (by decide) (by simp [shared])))
      fun he ↦ absurd he (hC.sh.ne (x := 4) (y := 6) (by decide) (by simp [shared]))⟩)
    fun o _ _ s c1 _ hc1 hpc _ _ hb ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · have hv : c.st.data.regs.get64 .rax = v := by
        have hl : (Sym.load 0 0 8).eval (Env.ofMachine c.st.data [(pool + 256#64, 8)] (fun _ ↦ 0) 0) = v :=
          load_reg (BitVec.add_zero _) hw
        have hcc := of_decide_eq_true (eq64.symm.trans hcc)
        rw [hl] at hcc
        exact hcc
      refine .inr ⟨hv ▸ hj2, ?_⟩
      have hw' := word_written hm' (r := 0) (o := 0) (n := 8) (b := pool + 256#64) (sz := 8) rfl (by decide)
        (v := .reg .rcx) (fun j hj ↦ by
          show findWrite 0 (0 + j) St.mem = _
          rw [h4]
          simp [findWrite, hj]) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw'
      have hrc : (Sym.reg .rcx).eval (Env.ofMachine c.st.data [(pool + 256#64, 8)] (fun _ ↦ 0) 0) = v + 1#64 :=
        hj1.trans (by rw [show reg c.st.data .rax = v from hv])
      rwa [hrc] at hw'
    · refine .inl (hw.of_agree fun j _ ↦ hm'.sameOutside_ro hwf _ fun ⟨w, hw', _⟩ ↦ ?_)
      rw [show (Sf, false).1.mem = [] from h5] at hw'
      cases hw'
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 202) (j := 205) hc1 hpc hb w201
    (by decide +kernel) fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact to_cut (j := 191) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)
  · exact .done _ (.inl ⟨201, by decide, h2, ha.pc.trans hh.2.2, he _ _ (by decide +kernel), fun _ ↦
      join_leaf ha hh.1 rfl rfl hh.2.1.1⟩)
  · have hb2 : Body m0 tb pool t num arr nT 205 c2.st.data 0 := he 205 0 (by decide +kernel)
    have hrs : rspOf s.data = frameOf m0 128 :=
      (hh.1.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
    refine .done _ (.inr ⟨h2, ha.pc.trans hh.2.2.1, (ret_keep h2 ha fun j hj ↦ ?_).trans hh.2.2.2, ?_, hb2⟩)
    · rw [hrs]
      exact frame_own hC.stk (by omega)
    · refine (ha.reg hh.1 (v := .ptr 4 (-576)) rfl).trans ?_
      show pool + 576#64 + BitVec.ofInt 64 (-576) = pool
      rw [BitVec.add_assoc]
      exact BitVec.add_zero _

/-- **The worker leaves a dispatch**: `exited` goes up by one. -/
theorem turn_exit (hC : Ctx rt Pk H I M0 M d1 m0 tb pool pk t num arr nT k T B)
    (h : LoopAt rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k 205 c) :
    Turn rt Pk T tb H I Any (Next rt Pk H I M0 σ1 d1 M m0 tb pool t num arr nT k) c := by
  obtain ⟨S', h1, h2, h3⟩ := stepOk_iff
    (show stepOk (init [8] [(.r14, .ptr 0 (-384))]) 205 8 (.ptr 0 0)
      (fun S ↦ S.mem == [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.lit 1)⟩])
      (lockAt code 205 (init [8] [(.r14, .ptr 0 (-384))])) = true by decide +kernel)
  have h3 := beq_iff_eq.mp h3
  have hreg : reg c.st.data .r14 = pool + 384#64 + BitVec.ofInt 64 (-384) :=
    (r14_eq h.body).trans ((BitVec.add_zero _).symm.trans ((BitVec.add_zero _).symm.trans (add_off (by decide))))
  have hm0 : Match (Env.ofMachine c.st.data [(pool + 384#64, 8)] (fun _ ↦ 0) 0) (init [8] [(.r14, .ptr 0 (-384))])
      c.st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hreg, trivial⟩ trivial (bounds := []) trivial (aliases := []) trivial
  have hne : (pool + 384#64, 8) ≠ (t, 8) := fun he ↦
    absurd he.symm (hC.sh.ne (x := 2) (y := 5) (by decide) (by simp [shared]))
  refine one_at hC h mem_exited hm0 (lock_step hC.code h1 (one_wf hC h mem_exited) hm0 h.pc) ptr0 h2 (r := 2)
    (fun s hm' hso hk ↦ ⟨hC.sh.know_put mem_exited hne h.ok.know hso hk, hC.sh.guar_put mem_exited hso
      (fun he ↦ absurd he.symm (hC.sh.ne (x := 0) (y := 5) (by decide) (by simp [shared])))
      (fun he ↦ absurd he.symm (hC.sh.ne (x := 4) (y := 5) (by decide) (by simp [shared]))) (fun _ v hw ↦ .inr ?_)
      fun he ↦ absurd he (hC.sh.ne (x := 5) (y := 6) (by decide) (by simp [shared]))⟩)
    fun c1 hc1 hpc hb ↦ ?_
  · have hw' := word_written hm' (r := 0) (o := 0) (n := 8) (b := pool + 384#64) (sz := 8) rfl (by decide)
      (v := .bin .add .W64 (.load 0 0 8) (.lit 1)) (fun j hj ↦ by
        rw [h3]
        simp [findWrite, hj]) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have hl : (Sym.load 0 0 8).eval (Env.ofMachine c.st.data [(pool + 384#64, 8)] (fun _ ↦ 0) 0) = v :=
      load_reg (BitVec.add_zero _) hw
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, add64, hl] at hw'
    exact hw'
  refine walk_to hC.set hC.sh hC.code hC.stk hC.rng hC.arrW hC.lenW
    hC.small (i' := 206) (j := 0) hc1 hpc hb w205 (by decide +kernel)
    fun lf hlf s c2 hh h2 ha he ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  exact to_cut (j := 207) (by decide) h2 (ha.pc.trans hh.2.2) (he _ _ (by decide +kernel)) (by decide)

end

end

end ProverAsm.Runtime.Worker.Loop
