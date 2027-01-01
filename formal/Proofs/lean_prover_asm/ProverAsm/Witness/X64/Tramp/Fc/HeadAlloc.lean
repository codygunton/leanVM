module

public import ProverAsm.Witness.X64.Tramp.Fc.Calls
public import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `from_committed`'s trampoline: from the entry to the first allocation's return

`head_go`: from the task loop's head, the call of `calloc` for the task's inputs, and after it `c49` in every state that the return
allows, the inputs' block (ghost `32`) the claim's newest, or `0`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

set_option Elab.async false

@[expose] public section

/-- What an allocation of `102400` bytes gave at `p` (`0` for a failure) to a claim that held the blocks `bs`: zeros, and it then holds
`bs'`. -/
def Alloc [Kraken.Labels] (x : Ctx) (p : BitVec 64) (bs bs' : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  p = 0 ∨ (p ≠ 0 ∧ Mapped d p 102400 ∧ NoWrap p 102400 ∧ BytesAt d p (List.replicate 102400 0) ∧ x.Held ((p, 102400) :: bs) ∧
    bs' = (p, 102400) :: bs)

theorem held_nil [Kraken.Labels] {x : Ctx} : x.Held [] := ⟨fun _ h ↦ (nomatch h), .nil⟩

/-- **The newest block and the claim's**: what the return of `calloc` for `102400` bytes says of them. -/
theorem alloc_of_back [Kraken.Labels] {x : Ctx} {bs bs' : List (BitVec 64 × Nat)} (h : x.Held bs) (hpos : ∀ b ∈ bs, 0 < b.2)
    {st st' : MachineState} (hq : CallocBack x.S x.S' x.R x.W x.m0 bs bs' st st')
    (hn : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = 102400) : Alloc x (reg st'.data .rax) bs bs' st'.data.dmem := by
  have hres := hq.2
  simp only [hn] at hres
  rcases hres with ⟨h0, -⟩ | ⟨hnew, -, hz, rfl⟩
  · exact .inl h0
  · obtain ⟨hm, hnw, ho, hap⟩ := hnew.fresh (low := fun _ ↦ False)
    refine .inr ⟨hnew.ne, hm, hnw, hz, ⟨List.forall_mem_cons.2 ⟨fun i hi ↦ (ho i hi).resolve_left id, h.1⟩, .cons (fun b hb ↦ ?_) h.2⟩, rfl⟩
    exact hap b.1 b.2 (hpos b hb) fun i hi ↦ .inr (.inr (.inr (.inr ⟨b, hb, Run.inRange_add hi⟩)))

/-- At `c49`: the head's facts, the inputs' allocation. -/
def P49 [Kraken.Labels] (x : Ctx) (bs' : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ ExtDone x x.start (g 25).toNat d.dmem ∧ d.df = false ∧ Alloc x (g 32) [] bs' d.dmem

section
variable [Host] {k n : Nat} {x : Ctx} {tb : BitVec 64} {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop}
  {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- A byte the cut's walk wrote in the frame region is on the claim's stack. -/
theorem Ok.frameLim (hx : Ok x) {c : Cut2} (hrs : c.rs = rs9) {g : Nat → BitVec 64}
    (h20 : g 20 = x.fr - 8#64) {d : MachineData} {lo hi : Nat} (hhi : hi ≤ 1416) {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(4, lo, hi)] a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  have : (c.regions g)[4]? = some (b, sz) := hb
  rw [Cut.regions_get, hrs] at this
  simp only [rs9, rs6, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  exact hx.frameIn (b := b) (by rw [← this.1, h20]) (lo := lo) (hi := hi) hhi h1 h2

/-- The ghosts after a call with the result `(.rax, j)` and no other: the others as before. -/
theorem gC_other {env : Env} {d : MachineData} {j i : Nat} (h : i ≠ j) :
    gC [] [(.rax, j)] [] env d i = env.vars i := by
  simp only [gC_rax, h, ↓reduceIte, sv, List.lookup, Option.getD_none]
  rfl

/-- **The inputs' allocation**: from the head, the call of `calloc`, and the walk from `c49` in every state that its return allows. -/
theorem head_go (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) head (Ph x) g st (rtRel x.Oth))
    (cont : ∀ g' st' bs', At2 k x.m0 48 x.Out (Hh x) c49 (P49 x bs') g' st' (rtRel x.Oth) → g' 25 = g 25 →
      Mid bs' st'.data.dmem ∧ AllocGo x.rt x.S tb x.R x.W x.m0 Mid stop End n bs' st') :
    AllocGo x.rt x.S tb x.R x.W x.m0 Mid stop End (n + 1) [] st := by
  obtain ⟨hb, ht, hext, hdf⟩ := hA.p
  have f20 := hb.1.1
  rw [AllocGo]
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hb []) (cuts := cuts) (jt := jumpTable code) wHead ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inr ?_), trivial⟩
  let env := head.envAt k g st.data
  have hrsp : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wHead_regs.1]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 20) (n := 1416) rfl, f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) wHead_within
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.frameLim (c := head) rfl f20 (by decide) h
  have hwr : (g 25).toNat ≤ x.stop := Nat.le_of_lt ht.2.1
  have hext1 := hext.frame hx hwr hW fun a h hin ↦ (hx.mineOff hin).1 (hWs a h)
  have hrdi : NativeRustcX64.reg st1.data .rdi = 102400#64 := hm.regs .rdi _ wHead_regs.2.1
  have hrsi : NativeRustcX64.reg st1.data .rsi = 1#64 := hm.regs .rsi _ wHead_regs.2.2
  have hpc' : Stop.Ok env k st1 (.call "calloc" c49.i) := hpc
  have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 102400 := by rw [hrdi, hrsi]; rfl
  refine ⟨⟨hW.mono fun a h ↦ .inr (.inl (hWs a h)), hm.kept_ro hA.wf⟩, .calloc
    (hx.heapCall hrsp (hA.kept.trans (hm.kept_ro hA.wf)).off (by call_rule hm.df.trans hdf))
    hpc'.1 (by rw [hn]; decide) fun st2 bs' hq ↦ cont _ st2 bs' (calloc_ret (A := head) (B := c49) (σc := []) (j := 32)
      (lim := [(4, 0, 8)]) (S := wHead.S0) (H' := Hh x) (P' := P49 x bs') hx hA
      (fun r b n hr i hi ↦ regions_fixed hx hA rfl rfl hb hr hi) hb hm hpc' hrsp hq wHead_call rfl rfl rfl (by decide)
      (fun _ _ ↦ rfl) (fun a h ↦ ?_) ?_) (gC_other (by decide))⟩
  · rcases h with h | h
    · exact .inl (covered_all (gC_gok _ _ _ _ _) wHead_cov h)
    · refine .inr (.inl ?_)
      show x.Exts x.start (gC [] [(.rax, 32)] [] env st2.data 25).toNat a
      rw [gC_other (by decide)]
      exact h
  · have e : ∀ i, i ≠ 32 → gC [] [(.rax, 32)] [] env st2.data i = g i := fun i h ↦ gC_other h
    have e32 : gC [] [(.rax, 32)] [] env st2.data 32 = NativeRustcX64.reg st2.data .rax := by
      simp [gC_rax, NativeRustcX64.reg]
    obtain ⟨⟨f20', f21⟩, f26, f22, f23, f24, f28⟩ := hb
    refine ⟨⟨⟨(e 20 (by decide)).trans f20', (e 21 (by decide)).trans f21⟩,
      (e 26 (by decide)).trans f26, (e 22 (by decide)).trans f22, (e 23 (by decide)).trans f23,
      (e 24 (by decide)).trans f24, (e 28 (by decide)).trans f28⟩, ?_, ?_, hq.1.df, ?_⟩
    · rw [TaskG, e 25 (by decide), e 29 (by decide)]
      exact ht
    · rw [e 25 (by decide)]
      exact hx.extBack (Nat.le_of_lt ht.2.1) hrsp hext1 hq.1
    · rw [e32]
      exact alloc_of_back held_nil (fun _ h ↦ (nomatch h)) hq hn

#guard_axioms head_go

end

end

end ProverAsm.Witness.X64.Tramp.Fc
