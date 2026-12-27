module

public import ProverX64V3Clmul.Ntt.Transform.GaWalks
import all ProverX64V3Clmul.Ntt.Transform.GaWalks
import ProverAsm.Heavy

/-!
# `transform`: from `__tls_get_addr`'s return to the first gathered pass's head

- `Call.DAt`: the facts from 461 on. Memory (`Call.FrGa`) is `transform`'s entry's but in the frame, the source's tag,
  the dispatcher's `IN_TASK` byte, and what the call of `__tls_get_addr` may have changed. The runtime is at the state
  of that call's return (`Call.RtTls`).
- `Call.memEdge`: a leaf at a cut after the call, for either path, from `Call.MemAt`, the part of `Call.DAt` that does
  not speak of the plan. The runtime's bytes are kept but those that it may have unmapped (`rtRel`).
- `Call.gaEdge`: `Call.memEdge` for the passes' cuts, with `Call.DAt`.
- `Call.s439`: 439 to 461 (`c461k`), the `IN_TASK` byte known `0`.

**The premises** on `IN_TASK`'s byte (`Call.ItOk`): it is in none of the call's regions, none of the runtime's, data
memory at the entry and in no GOT slot of the runtime.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## Bytes -/

theorem inR {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) : InRange b n a := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := b.isLt
  omega

theorem eq_one {a p : BitVec 64} (h : InRange a 1 p) : p = a := by
  unfold InRange at h
  bv_omega

theorem self_one (a : BitVec 64) : InRange a 1 a := by
  unfold InRange
  rw [BitVec.sub_self]
  decide

/-- One byte in a set `O` is apart from a range that has none of `O`'s bytes. -/
theorem apart_byte {O : BitVec 64 → Prop} {a b : BitVec 64} {n : Nat} (ha : O a)
    (hb : ∀ i < n, ¬ O (b + BitVec.ofNat 64 i)) : Apart a 1 b n := by
  unfold Apart
  by_contra hn
  obtain ⟨i, hi, e⟩ := addr_of_range (b := b) (a := a) (n := n) (by omega) (by omega)
  rw [e] at ha
  exact hb i hi ha

/-- The entry's RSP is `8` modulo `16`, so the frame's base is too. -/
theorem fbase_mod {x : BitVec 64} (h : x.toNat % 16 = 8) : (x - BitVec.ofNat 64 fsz).toNat % 16 = 8 := by
  have hf : (BitVec.ofNat 64 fsz).toNat = 624 := rfl
  rw [BitVec.toNat_sub, hf]
  omega

/-- A ghost below `n` that `σ`, naming ghosts from `n` on, keeps. -/
theorem gOf_lt [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat}
    (h : σ.all (fun q => decide (n ≤ q.1)) = true) (env : Env) {j : Nat} (hj : j < n) :
    gOf σ env j = env.vars j := by
  refine gOf_none ?_ env
  cases hl : σ.lookup j with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp h _ (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega

/-! ## The facts from 461 on -/

section
variable [Kraken.Labels]

/-- **`IN_TASK`'s byte `it` is apart from the call**: in none of the cuts' regions, none of the runtime's, data memory
at the entry, in no GOT slot of the runtime. -/
def Call.ItOk (c : Call) (it : BitVec 64) : Prop :=
  c.Out it ∧ ¬ c.σ.own it ∧ (c.m0.dmem.get? it).isSome ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, it ≠ gotAddr l + BitVec.ofNat 64 i

/-- The bytes that the code writes from 439 on: the frame, the source's tag, the `IN_TASK` byte. -/
def Call.WD (c : Call) (it p : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz p ∨ InRange (reg c.m0 .r8) 8 p ∨ InRange it 1 p

/-- **Memory from 461 on**: `transform`'s entry's but in the bytes that the code writes and in those that the call of
`__tls_get_addr` may have changed. -/
def Call.FrGa (c : Call) (Sc : Nat) (it : BitVec 64) (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun p => c.WD it p ∨ c.σ.own p ∨
    InRange (rspOf c.m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sc) Sc p ∨ Unm c.m0 p

/-- **The facts from 461 on**: the direction flag clear, the plan's numbers, the pass's first layer `start` (ghost
`80`), `IN_TASK`'s address (`81`), the source's tag at the pass's head (`82`), the stack argument's place, memory and
the runtime. -/
structure Call.DAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  plan : c.PlanAt g
  layer : g 80 = g 2
  addr : g 81 = it
  tag : g 82 = 3#64
  stk : g 17 + 632#64 = g 19
  mem : c.FrGa Sc it d
  rt : c.RtTls d

/-- **The memory and the runtime after a call of `__tls_get_addr`**, on either path: the direction flag clear,
`IN_TASK`'s address (ghost `81`), the stack argument's place, memory and the runtime. -/
structure Call.MemAt (c : Call) (Sc : Nat) (it : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  addr : g 81 = it
  stk : g 17 + 632#64 = g 19
  mem : c.FrGa Sc it d
  rt : c.RtTls d

variable {c : Call} {Sc : Nat} {it : BitVec 64} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- The passes' facts without the plan. -/
theorem Call.DAt.memAt (h : c.DAt Sc it g d) : c.MemAt Sc it g d := ⟨h.df, h.addr, h.stk, h.mem, h.rt⟩

omit [Kraken.Labels] in
/-- The plan's numbers for ghosts that agree below `30`. -/
theorem Call.PlanAt.congr (h : c.PlanAt g) (hg : ∀ j < 30, g' j = g j) : c.PlanAt g' := by
  obtain ⟨h20, h21, h22, h23, h24, h25, h26, h27, h29, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr⟩
  · rw [hg 20 (by decide)]; exact h20
  · rw [hg 21 (by decide)]; exact h21
  · rw [hg 22 (by decide)]; exact h22
  · rw [hg 23 (by decide)]; exact h23
  · rw [hg 24 (by decide)]; exact h24
  · rw [hg 25 (by decide)]; exact h25
  · rw [hg 26 (by decide)]; exact h26
  · rw [hg 27 (by decide)]; exact h27
  · rw [hg 29 (by decide)]; exact h29

/-- The facts for ghosts that agree below `83`. -/
theorem Call.DAt.congr (h : c.DAt Sc it g d) (hg : ∀ j < 83, g' j = g j) : c.DAt Sc it g' d where
  df := h.df
  plan := h.plan.congr fun j hj => hg j (by omega)
  layer := by rw [hg 80 (by decide), hg 2 (by decide)]; exact h.layer
  addr := by rw [hg 81 (by decide)]; exact h.addr
  tag := by rw [hg 82 (by decide)]; exact h.tag
  stk := by rw [hg 17 (by decide), hg 19 (by decide)]; exact h.stk
  mem := h.mem
  rt := h.rt

/-- **The runtime across writes** that keep data memory, on bytes that are none of its, data memory at the entry and in
none of its GOT slots. -/
theorem Call.RtTls.step (h : c.RtTls d) {W : BitVec 64 → Prop} (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) : c.RtTls d' := by
  obtain ⟨σ', ⟨hi, hla, hg⟩, hlive, hown, hth, hh⟩ := h
  have no : ∀ p, W p → ¬ (c.m0.dmem.get? p).isNone := fun p hw hn => by
    have := (hW p hw).2.1
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  refine ⟨σ', ⟨c.rt.inv_frame σ' _ _ hi fun p hp => hs p fun hw => ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hs fun l hl i hi' hw => (hW _ hw).2.2 l hl i hi' rfl⟩,
    hlive, hown, hth, fun p hp hu => ?_⟩
  · rcases hown p hp with h1 | h1
    · exact (hW p hw).1 h1
    · exact no p hw h1
  · have e : d'.dmem.get? p = d.dmem.get? p := hs p fun hw => no p hw hu
    rw [e]
    exact hh p hp hu

end

/-! ## A walk's writes and a cut's aliases -/

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **A byte that the code writes** is none of the runtime's, data memory at the entry and in no GOT slot. -/
theorem Pre.priv (h : Pre c) (hit : c.ItOk it) {p : BitVec 64} (hp : c.WD it p) :
    ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have hstk := h.stackOk
  have hS0 := hstk.1
  have hS1 := hstk.2.1
  rcases hp with hp | hp | hp
  · -- the frame is on the stack
    have hf : fsz = 624 := rfl
    have hst := h.stack
    have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
      ProverAsm.Commit.X64.toNat_sub_ofNat hS0
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hp
    have hs : InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) p := inR (by rw [hlo]; omega) (by rw [hlo]; omega)
    have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      rw [hlo]
      omega
    refine ⟨h.pre.2.2.1.2.2.2.1 p hs, ?_, fun l hl i hi e => h.pre.2.2.1.2.2.2.2.2 l hl i hi (e ▸ hs)⟩
    obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hnw hs
    rw [e]
    exact hstk.2.2 i hi
  · -- the source's record
    obtain ⟨ev, tb, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := h.args
    have msrc : (reg c.m0 .r8, 32) ∈
        c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
      List.mem_append_left _ (by simp [TransformArgs.regions, hr8])
    obtain ⟨hos, hno, hgot⟩ := hall _ msrc
    have hin : InRange (reg c.m0 .r8) 32 p := Nat.lt_of_lt_of_le hp (by decide)
    obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hos.1 hin
    obtain ⟨hall0, -⟩ := h.entry_facts
    have hm := (hall0 (reg c.m0 .r8, 32) (by simp)).2 i hi
    refine ⟨fun ho => hno i hi (by rw [e] at ho; exact ho), by rw [e]; exact hm, fun l hl j hj e' =>
      hgot l hl j hj (by rw [← e']; exact hin)⟩
  · rw [eq_one hp]
    exact hit.2

/-- **The facts across the code's own writes**, the ghosts below `83` kept. -/
theorem Call.DAt.step {g g' : Nat → BitVec 64} {d d' : MachineData} (h : c.DAt Sc it g d)
    (hp : Pre c) (hit : c.ItOk it) (hg : ∀ j < 83, g' j = g j)
    (hdf : d'.df = false) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (c.WD it)) :
    c.DAt Sc it g' d' := by
  have h1 := h.congr hg
  exact ⟨hdf, h1.plan, h1.layer, h1.addr, h1.tag, h1.stk,
    fun p hq => (hs p fun hw => hq (Or.inl hw)).trans (h.mem p hq), h.rt.step hk hs fun p hw => hp.priv hit hw⟩

/-- `Call.DAt.step` without the plan, the ghosts `17`, `19` and `81` kept. -/
theorem Call.MemAt.step {g g' : Nat → BitVec 64} {d d' : MachineData} (h : c.MemAt Sc it g d)
    (hp : Pre c) (hit : c.ItOk it) (h17 : g' 17 = g 17) (h19 : g' 19 = g 19) (h81 : g' 81 = g 81)
    (hdf : d'.df = false) (hk : Kept d.dmem d'.dmem) (hs : SameOutside d.dmem d'.dmem (c.WD it)) :
    c.MemAt Sc it g' d' :=
  ⟨hdf, h81.trans h.addr, by rw [h17, h19]; exact h.stk,
    fun p hq => (hs p fun hw => hq (Or.inl hw)).trans (h.mem p hq), h.rt.step hk hs fun p hw => hp.priv hit hw⟩

/-- The bytes that a walk from a cut from 461 on writes. -/
theorem Call.wd_of_lim {A : Cut2} (hAr : A.rs = gaRs) {g : Nat → BitVec 64} {d : MachineData}
    (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8) (h81 : g 81 = it) {a : BitVec 64}
    (ha : InLim (A.envAt k g d) dirtyG a) : c.WD it a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have r0 : (A.envAt k g d).regions[0]? = some (g 17, fsz + 8) := regions_at (by rw [hAr]; rfl)
  have r3 : (A.envAt k g d).regions[3]? = some (g 8, 32) := regions_at (by rw [hAr]; rfl)
  have r7 : (A.envAt k g d).regions[7]? = some (g 81, 1) := regions_at (by rw [hAr]; rfl)
  simp only [dirtyG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have hb' : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb'
    rw [h17] at h1 h2
    exact Or.inl (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2)
  · have hb' : some (g 8, 32) = some (b, sz) := r3.symm.trans hb
    cases hb'
    rw [h8] at h1 h2
    exact Or.inr (Or.inl (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2))
  · have hb' : some (g 81, 1) = some (b, sz) := r7.symm.trans hb
    cases hb'
    rw [h81] at h1 h2
    exact Or.inr (Or.inr (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2))

/-- **The aliases** of a cut from 461 on: the stack argument's and `IN_TASK`'s address. -/
theorem ga_alias {B : Cut2} (hBr : B.rs = gaRs) (hBa : B.aliases = gaA) {g : Nat → BitVec 64} {d : MachineData}
    (h : g 17 + 632#64 = g 19) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have b0 : (B.envAt k g d).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  have b6 : (B.envAt k g d).base 6 = g 19 := Env.base_eq (regions_at (j := 19) (n := 8) (by rw [hBr]; rfl))
  have b7 : (B.envAt k g d).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) (by rw [hBr]; rfl))
  rw [hBa] at hq
  simp only [gaA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (B.envAt k g d).base 0 + BitVec.ofInt 64 632 = (B.envAt k g d).base 6 + BitVec.ofInt 64 0
    rw [b0, b6, show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  · show g 81 = (B.envAt k g d).base 7 + BitVec.ofInt 64 0
    rw [b7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The machine at a cut `B`** after the call of `__tls_get_addr`: some ghosts, the facts `P`. -/
def Call.Lands (c : Call) (k : Nat) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (s : MachineState) :
    Prop :=
  ∃ g, At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own)

/-- **A leaf at a cut after a call of `__tls_get_addr`**, its regions `gaRs`: from a cut `A` with `Call.MemAt`, under
`σ` that keeps the ghosts `17`, `19` and `81`, to `B` with its aliases and its facts, given them from `Call.MemAt`
there. -/
theorem Call.memEdge (hp : Pre c) (hit : c.ItOk it) {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs)
    (hBb : B.bounds = []) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    {S : SState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own))
    (hD : c.MemAt Sc it g st.data) (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 8 S dirtyG = true)
    (hcov : (A.dirty ++ dirtyG).all (covered σ [] A B) = true) (e17 : gOf σ (A.envAt k g st.data) 17 = g 17)
    (e19 : gOf σ (A.envAt k g st.data) 19 = g 19) (e81 : gOf σ (A.envAt k g st.data) 81 = g 81)
    (hal : c.MemAt Sc it (gOf σ (A.envAt k g st.data)) s.data → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) s.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : c.MemAt Sc it (gOf σ (A.envAt k g st.data)) s.data → P' (gOf σ (A.envAt k g st.data)) s.data) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) s (rtRel c.σ.own) := by
  have hw : writesWithin S dirtyG = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have hs : SameOutside st.data.dmem s.data.dmem (c.WD it) :=
    (hm.sameOutside_within hA.wf hw).mono fun a ha => Call.wd_of_lim (k := k) hAr h17 h8 hD.addr ha
  have hD' : c.MemAt Sc it (gOf σ (A.envAt k g st.data)) s.data :=
    hD.step hp hit e17 e19 e81 (hm.df.trans hD.df) (hm.kept_ro hA.wf) hs
  exact hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide)) (hal hD')
    (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (fun _ _ => rfl) hcov (fun _ h => h) a ha) (hP hD')

/-- **A leaf at a cut from 461 on**: from a cut `A` with the facts `Call.DAt`, under `σ` naming ghosts from `83` on, to
`B` with its facts, given them from `Call.DAt` there. -/
theorem Call.gaEdge (hp : Pre c) (hit : c.ItOk it) {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs)
    (hBa : B.aliases = gaA) (hBb : B.bounds = []) {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st s : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own)) (hD : c.DAt Sc it g st.data)
    (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 8 S dirtyG = true) (hcov : (A.dirty ++ dirtyG).all (covered σ [] A B) = true)
    (hσ : σ.all (fun q => decide (83 ≤ q.1)) = true)
    (hP : c.DAt Sc it (gOf σ (A.envAt k g st.data)) s.data → P' (gOf σ (A.envAt k g st.data)) s.data) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) s (rtRel c.σ.own) := by
  have hlo : ∀ j < 83, gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_lt hσ (A.envAt k g st.data) hj
  have h1 := hD.congr hlo
  exact Call.memEdge hp hit hAr hBr hBb hA hD.memAt hm hpc hok hcov (hlo 17 (by decide)) (hlo 19 (by decide))
    (hlo 81 (by decide)) (fun h => ga_alias hBr hBa h.stk)
    fun h => hP ⟨h.df, h1.plan, h1.layer, h1.addr, h1.tag, h1.stk, h.mem, h.rt⟩

/-! ## 439 to 461 -/

/-- **The pass's head's bound**: `208(%rsp)` is 16-aligned. -/
theorem c461_bounds {g : Nat → BitVec 64} {d : MachineData} (h : (g 17).toNat % 16 = 8) :
    ∀ q ∈ c461.bounds, (q.1.eval (c461.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [show c461.bounds = [alignFactAt 0 216 16] from rfl, List.mem_singleton] at hq
  subst hq
  have hb : (c461.envAt k g d).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) rfl)
  show (BinOp.apply .and .W64 ((c461.envAt k g d).base 0 + BitVec.ofInt 64 216) (BitVec.ofNat 64 15)).toNat < 1
  have h15 : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
    intro x
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4
  rw [h15, hb, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, h]
  decide

/-- **`c461` with the `IN_TASK` byte known `0`.** -/
theorem Call.at461k {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c461 P g s (rtRel c.σ.own))
    (hz : s.data.dmem.get? (g 81) = some 0) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c461k P g s (rtRel c.σ.own) := by
  have hm := hA.m
  refine ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩,
    { hm with known := fun w hw i hi => ?_ }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  have hw' : w ∈ gaW (.var 82) ++ [⟨7, 0, 1, .lit 0⟩] := hw
  rcases List.mem_append.mp hw' with h | h
  · exact hm.known w (List.mem_append_left _ h : w ∈ gaW (.var 82) ++ []) i hi
  · have hw1 : w = ⟨7, 0, 1, .lit 0⟩ := List.mem_singleton.mp h
    subst hw1
    have hi1 : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have b7 : (c461k.envAt k g s.data).base 7 = g 81 := Env.base_eq (regions_at (j := 81) (n := 1) rfl)
    show s.data.dmem.get? ((c461k.envAt k g s.data).base 7 + BitVec.ofNat 64 0) = some (byteOf (BitVec.ofNat 64 0) 0)
    rw [b7, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hz]
    rfl

/-- A ghost function `gOf σ` is `σ`'s. -/
theorem gOf_ok (σ : List (Nat × Sym)) (E : Env) : GOk σ [] E (gOf σ E) := fun _ _ => rfl

/-- `σ461`'s ghosts. -/
theorem σ461_vals (E : Env) : gOf σ461 E 80 = E.vars 2 ∧
    gOf σ461 E 81 = BinOp.apply .add .W64 (E.vars 30) (addrOf inTaskDtpoffLabel) ∧ gOf σ461 E 82 = 3#64 ∧
    ∀ j < 80, gOf σ461 E j = E.vars j :=
  ⟨rfl, rfl, rfl, fun _ hj => gOf_lt (n := 80) (by decide) E hj⟩

/-- The stack argument's alias at 439, on the ghosts. -/
theorem c439_stk {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439 P g s (rtRel c.σ.own)) : g 17 + 632#64 = g 19 := by
  have b0 : (c439.envAt k g s.data).base 0 = g 17 :=
    Env.base_eq (regions_at (A := c439) (r := 0) (j := 17) (n := fsz + 8) rfl)
  have b6 : (c439.envAt k g s.data).base 6 = g 19 :=
    Env.base_eq (regions_at (A := c439) (r := 6) (j := 19) (n := 8) rfl)
  have hal : (c439.envAt k g s.data).base 0 + BitVec.ofInt 64 632 =
      (c439.envAt k g s.data).base 6 + BitVec.ofInt 64 0 := hA.m.aliases (.ptr 0 632) 6 0 rfl
  rw [b0, b6, show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
    BitVec.add_zero] at hal
  exact hal

/-- A walk that writes the frame only, from a cut whose region `0` is the frame. -/
theorem Call.frame_writes {A : Cut2} (hA0 : A.rs[0]? = some (17, fsz + 8)) {g : Nat → BitVec 64} {d d' : MachineData}
    {S : SState} (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (hwf : (A.envAt k g d).WFRo)
    (hm : Match (A.envAt k g d) S d') (hw : writesWithin S limF = true) :
    SameOutside d.dmem d'.dmem (InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz) := by
  have r0 : (A.envAt k g d).regions[0]? = some (g 17, fsz + 8) := regions_at hA0
  refine (hm.sameOutside_within hwf hw).mono fun a ⟨x, hx, b, sz, hb', h1, h2⟩ => ?_
  simp only [limF, List.mem_singleton] at hx
  subst hx
  have hb1 : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb'
  cases hb1
  rw [h17] at h1 h2
  exact inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2

/-- **The `IN_TASK` byte as a new region** `7` of a cut `B`, from a cut `A` none of whose regions is born. -/
theorem fresh_byte {A B : Cut2} {σ : List (Nat × Sym)} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {s s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s (rtRel c.σ.own)) (hAb : A.born = [])
    (hBl : B.rs.length = 8) (hB7 : B.rs[7]? = some (81, 1)) (hBb : 7 ∈ B.born)
    (hv : GOk σ [] (A.envAt k g s.data) g') (hinh : inherits σ [] A.toCut B.toCut 7 = true)
    (h81 : g' 81 = it) (hO : c.Out it) (hmap : Mapped s1.data.dmem it 1) : Fresh2 c.m0 s1.data c.Out B g' 7 := by
  intro r hr b n hb
  have hr8 : r < B.rs.length := regions_lt hb
  obtain rfl : r = 7 := by omega
  have r7 : (B.regions g')[7]? = some (g' 81, 1) := by
    rw [Cut.regions_get, hB7]
    rfl
  have hb1 : (it, 1) = (b, n) := by
    rw [← h81]
    exact Option.some.inj (r7.symm.trans hb)
  have eb : it = b := congrArg Prod.fst hb1
  have en : 1 = n := congrArg Prod.snd hb1
  subst eb en
  refine ⟨hmap, ?_, fun r2 b2 n2 hne hb2 _ => ?_, fun h => (h hBb).elim, fun _ i hi => ?_⟩
  · unfold NoWrap
    have := it.isLt
    omega
  · have hr2 : r2 < B.rs.length := regions_lt hb2
    obtain ⟨r', nA, -, hA', hn⟩ := inherited (A := A) (B := B) (g := g) (d := s.data)
      (ret := (Host.addrOf (k + A.ret)).toBitVec) (g' := g') hv hinh (show r2 < 7 by omega) hb2
    exact apart_byte (O := c.Out) hO fun i hi =>
      hA.outer r' b2 nA hA' (by rw [hAb]; exact List.not_mem_nil) i (by omega)
  · obtain rfl : i = 0 := by omega
    rw [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _]
    exact Or.inl hO

/-- **An edge** with its covering a check. -/
theorem next_cov {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {S : SState} {σ : List (Nat × Sym)} {q : Nat} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st (rtRel c.σ.own))
    (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 σ A B q S lim = true) (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hfr : Fresh2 c.m0 s.data c.Out B (gOf σ (A.envAt k g st.data)) q)
    (hal : ∀ x ∈ B.aliases, x.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) s.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).base x.2.1 + BitVec.ofInt 64 x.2.2)
    (hbd : ∀ x ∈ B.bounds, (x.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) s.data)).toNat < x.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) s.data) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) s (rtRel c.σ.own) :=
  hA.next hm hpc hok hfr hal hbd
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (gOf_ok σ (A.envAt k g st.data)) hcov
      (fun _ h => h) a ha) hP

/-- **The facts at 461** from those at 439, across the walk's writes. -/
theorem Call.at461D (hp : Pre c) (hit : c.ItOk it) {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel)
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : c.P439 Sc tb g d) (hstk : g 17 + 632#64 = g 19)
    (h80 : g' 80 = g 2) (h81 : g' 81 = BinOp.apply .add .W64 (g 30) (addrOf inTaskDtpoffLabel))
    (h82 : g' 82 = 3#64) (hlo : ∀ j < 80, g' j = g j) (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz)) : c.DAt Sc it g' d' := by
  obtain ⟨hdf0, hpl, h30, hfr, hrt⟩ := h
  have e81 : g' 81 = it := by
    rw [h81, h30, he]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hD0 : c.DAt Sc it g' d :=
    ⟨hdf0, hpl.congr fun j hj => hlo j (by omega), by rw [h80, hlo 2 (by decide)], e81, h82,
      by rw [hlo 17 (by decide), hlo 19 (by decide)]; exact hstk,
      fun p hq => hfr p fun h => hq (h.imp_left Or.inl), hrt⟩
  exact hD0.step hp hit (fun _ _ => rfl) (hdf.trans hdf0) hk (hs.mono fun _ h => Or.inl h)

/-- **The edge from 439's walk to `c461`.** -/
theorem Call.edge439 (hp : Pre c) (hit : c.ItOk it) {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel)
    {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439 (c.P439 Sc tb) g s (rtRel c.σ.own))
    (hb : Mapped s.data.dmem it 1) (hm : Match (c439.envAt k g s.data) w439.S0 s1.data)
    (hpc : s1.pc = Host.addrOf (k + c461.i)) :
    ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c461 (c.DAt Sc it) g' s1 (rtRel c.σ.own) := by
  obtain ⟨h80, h81, h82, hlo⟩ := σ461_vals (c439.envAt k g s.data)
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hk1 : Kept s.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hs := Call.frame_writes (c := c) (A := c439) rfl h17 hA.wf hm w439_w
  have hD : c.DAt Sc it (gOf σ461 (c439.envAt k g s.data)) s1.data :=
    Call.at461D hp hit he hA.p (c439_stk hA) h80 h81 h82 hlo hm.df hk1 hs
  have hal : (gOf σ461 (c439.envAt k g s.data) 17).toNat % 16 = 8 := by
    rw [hlo 17 (by decide), show (c439.envAt k g s.data).vars 17 = g 17 from rfl, h17]
    exact fbase_mod hp.align
  have hfr : Fresh2 c.m0 s1.data c.Out c461 (gOf σ461 (c439.envAt k g s.data)) 7 :=
    fresh_byte (A := c439) (B := c461) (σ := σ461) hA rfl rfl rfl (List.mem_singleton_self 7)
      (gOf_ok σ461 (c439.envAt k g s.data)) w439_inh hD.addr hit.1 fun i hi => hk1 _ (hb i hi)
  exact ⟨gOf σ461 (c439.envAt k g s.data), next_cov (A := c439) (B := c461) (σ := σ461) (S := w439.S0) hA hm hpc
    w439_0 w439_cov hfr (ga_alias (B := c461) rfl rfl hD.stk) (c461_bounds hal) hD⟩

omit [Host] in
/-- The directive of `c461`. -/
theorem c461_i : c461.i = 461 := rfl

/-- **The byte `IN_TASK` across 439's walk**, which writes the frame only. -/
theorem Call.byte439 (hit : c.ItOk it) {g : Nat → BitVec 64} {s s1 : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c439 P g s (rtRel c.σ.own)) (hb : WordAt s.data.dmem it 1 0)
    (hm : Match (c439.envAt k g s.data) w439.S0 s1.data) : s1.data.dmem.get? it = some 0 := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hs := Call.frame_writes (c := c) (A := c439) rfl h17 hA.wf hm w439_w
  have hnf : ¬ InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz it := fun h =>
    hit.1 ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)⟩
  have h0 : s.data.dmem.get? (it + BitVec.ofNat 64 0) = some 0 :=
    ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hb 0 (by decide)
  rw [show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h0
  exact (hs it hnf).trans h0

/-- **439 to 461**: the pass's head with `Call.DAt` and the `IN_TASK` byte `0`, `it` the byte's address. No stop is on
the way. -/
theorem Call.s439 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    {tb : BitVec 64} (he : it = tb + addrOf inTaskDtpoffLabel) {s : MachineState}
    (hA : c.Lands k c439 (c.P439 Sc tb) s) (hb : WordAt s.data.dmem it 1 0) :
    Eventually (step1 Host.exe) (c.Lands k c461k (c.DAt Sc it)) s := by
  obtain ⟨g, hA⟩ := hA
  refine At2.walk (cuts := gCuts) (jt := jt) hk hA w439 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : s1.pc = Host.addrOf (k + 461) := hpc
  obtain ⟨g', hB⟩ := Call.edge439 hp hit he hA hb.1 hm (by rw [c461_i]; exact hpc')
  have hz : s1.data.dmem.get? (g' 81) = some 0 := by
    rw [hB.p.addr]
    exact Call.byte439 hit hA hb hm
  exact .done _ ⟨g', Call.at461k hB hz⟩

end

end

#guard_axioms Pre.priv
#guard_axioms Call.RtTls.step
#guard_axioms Call.memEdge
#guard_axioms Call.gaEdge
#guard_axioms Call.s439

end ProverX64V3Clmul.Ntt.Transform
