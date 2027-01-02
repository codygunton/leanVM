module

public import ProverAsm.Witness.X64.BlockLanes.Facts
public import ProverAsm.Witness.X64.BlockLanes.Cuts
public import ProverAsm.Witness.X64.BlockLanes.Stops
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `block_lanes_into`'s body: the cut kit

What every step of the cut proof from directive `10` on uses (`Cuts.rs`, the frame region `6`):

- `regions_rs`, `base_rs`: the regions and their bases, the ghosts `17`, `5`, `3`, `18` to `21`;
- `BaseG`, `baseG_of`: the ghosts' meanings, from the entry (`Fixed`) and the GOT labels;
- `Ok.limFrame`, `Ok.dirtyScratch`: the frame region and the cuts' dirty ranges are on the stack;
- `frameAlign_ok`, `stop_leaf`, `rsp_call`;
- `Ok.regionMapped`, `Ok.callEff`, `rtFoot`: a call into the runtime, as `At2.call` asks for it;
- `rtNow_leaf`, `Ok.blockNotLeaf`, `Ok.blockNotCall`: the runtime and the bytes of the function's
  live blocks survive a leaf's frame writes and a call into the runtime.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

theorem malloc_mem : "malloc" ∈ runtimeSyms := by decide
theorem calloc_mem : "calloc" ∈ runtimeSyms := by decide
theorem free_mem : "free" ∈ runtimeSyms := by decide

/-! ## The regions -/

/-- The regions from directive `10` on. -/
theorem regions_rs {c : Cut2} (hc : c.rs = rs) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 24) ∨ (r = 2 ∧ b = g 3 ∧ n = 24) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) ∨ (r = 4 ∧ b = g 19 ∧ n = 8) ∨ (r = 5 ∧ b = g 20 ∧ n = 8) ∨
      (r = 6 ∧ b = g 21 ∧ n = 1256) := by
  rw [Cut.regions_get, hc] at h
  match r, h with
  | 0, h => simp [rs] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [rs] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
  | 2, h => simp [rs] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | 3, h => simp [rs] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
  | 4, h => simp [rs] at h; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
  | 5, h => simp [rs] at h
            exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | 6, h => simp [rs] at h
            exact .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm⟩)))))
  | r + 7, h => simp [rs] at h

section
variable [Host] {k : Nat} {x : Ctx}

/-- The bases of a cut from directive `10` on: its regions' ghosts. -/
theorem base_rs {c : Cut2} (hrs : c.rs = rs) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).base 0 = g 17 ∧ (c.envAt k g d).base 1 = g 5 ∧
      (c.envAt k g d).base 2 = g 3 ∧ (c.envAt k g d).base 3 = g 18 ∧
      (c.envAt k g d).base 4 = g 19 ∧ (c.envAt k g d).base 5 = g 20 ∧
      (c.envAt k g d).base 6 = g 21 := by
  have e : ∀ r, (c.envAt k g d).base r = ((rs[r]?).map (fun p ↦ g p.1)).getD 0 := fun r ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs, Option.map_map]; rfl
  exact ⟨e 0, e 1, e 2, e 3, e 4, e 5, e 6⟩

/-- Region `6` of a cut from directive `10` on, the frame's. -/
theorem region6 {c : Cut2} (hrs : c.rs = rs) {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[6]? = some (b, sz)) :
    b = g 21 ∧ sz = 1256 := by
  have : (c.regions g)[6]? = some (b, sz) := hb
  rcases regions_rs hrs this with h | h | h | h | h | h | h <;>
    first | exact h.2 | exact absurd h.1 (by decide)

/-- Region `0` of a cut from directive `10` on, the entry frame. -/
theorem region0 {c : Cut2} (hrs : c.rs = rs) {g : Nat → BitVec 64} {d : MachineData}
    {b : BitVec 64} {sz : Nat} (hb : (c.envAt k g d).regions[0]? = some (b, sz)) :
    b = g 17 ∧ sz = 56 := by
  have : (c.regions g)[0]? = some (b, sz) := hb
  rcases regions_rs hrs this with h | h | h | h | h | h | h <;>
    first | exact h.2 | exact absurd h.1 (by decide)

/-! ## The ghosts -/

/-- **The ghosts' meanings** from directive `10` on: the pushes, the result, the slot, the GOT
slots of `malloc`, `calloc` and `free`, the frame region. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 17 = x.rsp0 - 48#64 ∧ g 5 = x.res ∧ g 3 = x.slot ∧ g 18 = gotAddr "malloc" ∧
    g 19 = gotAddr "calloc" ∧ g 20 = gotAddr "free" ∧ g 21 = x.fr - 8#64

variable {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- `g 17` at a cut: the pushes' address. -/
theorem g17_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 17 = x.rsp0 - 48#64 := by
  have := hA.fixed.base
  simp only [Ctx.rsp0] at *
  rw [← this]; exact (BitVec.add_sub_cancel _ _).symm

/-- `g 5` at a cut: the result. -/
theorem g5_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 5 = x.res := hA.fixed.regs .rdi

/-- `g 3` at a cut: the slot. -/
theorem g3_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 3 = x.slot := hA.fixed.regs .rdx

/-- `g 4` at a cut: `depth`, RSI at the entry. -/
theorem g4_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) : g 4 = reg x.m0 .rsi := hA.fixed.regs .rsi

/-- A GOT slot's ghost at a cut from directive `10` on: its label. -/
theorem gotG_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs) (hl : c.labels = labs) :
    g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "calloc" ∧ g 20 = gotAddr "free" := by
  obtain ⟨-, -, -, b3, b4, b5, -⟩ := base_rs (k := k) (g := g) (d := st.data) hrs
  have l3 := hA.m.labels "malloc@GOTPCREL" 3 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
  have l4 := hA.m.labels "calloc@GOTPCREL" 4 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
  have l5 := hA.m.labels "free@GOTPCREL" 5 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
  rw [b3] at l3
  rw [b4] at l4
  rw [b5] at l5
  exact ⟨l3, l4, l5⟩

/-- **The ghosts' meanings at a cut** from directive `10` on, given the frame region's. -/
theorem baseG_of (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs) (hl : c.labels = labs)
    (h21 : g 21 = x.fr - 8#64) : BaseG x g :=
  have h := gotG_of hA hrs hl
  ⟨g17_of hA, g5_of hA, g3_of hA, h.1, h.2.1, h.2.2, h21⟩

/-! ## The frame -/

/-- **The frame's region is on the stack.** -/
theorem Ok.limFrame (hx : Ok x) (hrs : c.rs = rs) {d : MachineData} (h21 : g 21 = x.fr - 8#64)
    {a : BitVec 64} (h : InLim (c.envAt k g d) [(6, 0, 1256)] a) : scratchRet x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨rfl, rfl⟩ := region6 hrs hb
  exact hx.frameIn h21 (lo := 0) (hi := 1256) (by decide) h1 h2

/-- **The dirty ranges of a cut from directive `10` on are on the scratch stack**: the pushes and
the frame's region. -/
theorem Ok.dirtyScratch (hx : Ok x) (hrs : c.rs = rs) (hd : c.dirty = [(0, 0, 48), (6, 0, 1256)])
    {d : MachineData} (h17 : g 17 = x.rsp0 - 48#64) (h21 : g 21 = x.fr - 8#64) {a : BitVec 64}
    (h : InLim (c.envAt k g d) c.dirty a) : scratch x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  have hbig := hx.big
  unfold StackOk at hst
  rw [hd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := region0 hrs hb
    rw [h17] at h1 h2
    have e : (x.rsp0 - 48#64).toNat = x.rsp0.toNat - 48 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
    rw [e] at h1 h2
    exact hx.scratchOf (by simp only at h1; omega) (by simp only at h2; omega)
  · obtain ⟨rfl, rfl⟩ := region6 hrs hb
    rw [h21] at h1 h2
    have e : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e] at h1 h2
    exact hx.scratchOf (by simp only at h1; omega) (by simp only at h2; omega)

/-- The frame's alignment bound. -/
theorem frameAlign_bv (hx : Ok x) {b : BitVec 64} (h21 : b = x.fr - 8#64) :
    ((b + BitVec.ofInt 64 8) &&& BitVec.ofNat 64 31).toNat < 1 := by
  rw [h21, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel, BitVec.toNat_and,
    show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hx.fr_toNat.1
  omega

/-- **The frame's alignment** at a cut from directive `10` on. -/
theorem frameAlign_ok (hx : Ok x) (hrs : c.rs = rs) (hb : c.bounds = [frameAlign])
    {d : MachineData} (h21 : g 21 = x.fr - 8#64) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hb] at hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact frameAlign_bv hx ((base_rs hrs).2.2.2.2.2.2.trans h21)

/-- RSP at a call: the frame region's base. -/
theorem rsp_call (hrs : c.rs = rs) {d d1 : MachineData} {S : SState}
    (hm : Match (c.envAt k g d) S d1) (hr : S.reg .rsp = some (.ptr 6 0)) : rspOf d1 = g 21 := by
  rw [show rspOf d1 = _ from hm.regs .rsp _ hr]
  show (c.envAt k g d).base 6 + BitVec.ofInt 64 0 = _
  rw [(base_rs hrs).2.2.2.2.2.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A call of a stop entry, reached by a walk from a cut**: the leaf at one of `stopSites` with
RSP the frame and the alignment `8` in RDI is at a failed allocation's stop. -/
theorem stop_leaf (href : Host.refuses) {m0 : MachineData} {rel : Option (BitVec 64 → Prop)}
    (hp : Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k)
    {st' : MachineState} (hA : At2 k m0 48 Out H c P g st rel) (hrs : c.rs = rs) {S : SState}
    (hm : Match (c.envAt k g st.data) S st'.data) (hregs : S.reg .rsp = some (.ptr 6 8) ∧ S.reg .rdi = some (.lit 8))
    {i : Nat} (hi : i ∈ stopSites) (hpc : st'.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) FailStop st' := by
  have hb : (c.envAt k g st.data).regions[6]? = some (g 21, 1256) := by
    show (c.regions g)[6]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hr : rspOf st'.data = g 21 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hregs.1]
    show (c.envAt k g st.data).base 6 + BitVec.ofInt 64 8 = _
    rw [(base_rs hrs).2.2.2.2.2.2]; rfl
  have hnw := hA.wf.noWrap 6 _ _ hb
  have hk := hm.kept_ro hA.wf
  have hdi : st'.data.regs.get64 .rdi ≠ 0 := by
    rw [show st'.data.regs.get64 .rdi = _ from hm.regs .rdi _ hregs.2]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  obtain ⟨d, pc⟩ := st'
  simp only at hpc hr
  subst hpc
  refine stop_at hp hi hdi href (fun j hj ↦ ?_) ?_
  · rw [hr, BitVec.add_sub_cancel]
    exact hk _ (hA.wf.mapped 6 _ _ hb j (by omega))
  · rw [hr, BitVec.add_sub_cancel]
    unfold NoWrap at *; omega

/-- A byte of the stack is data memory at a cut. -/
theorem Ok.stackAt (hx : Ok x) (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) {p : BitVec 64}
    (hp : scratchRet x.m0 x.S p) : (st.data.dmem.get? p).isSome :=
  hA.kept.off _ (hx.stackOff hp).1 (hx.stackMapped hp)

/-! ## Calls -/

/-- **The bytes of a cut's regions from directive `10` on were data memory at the entry.** -/
theorem Ok.regionMapped (hx : Ok x) (hrs : c.rs = rs) (hB : BaseG x g) {r : Nat} {b : BitVec 64}
    {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨h17, h5, h3, h18, h19, h20, h21⟩ := hB
  rcases regions_rs hrs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [h17]; exact hx.stackMapped (hx.pushByte hi)
  · rw [h5]; exact hx.resMapped i hi
  · rw [h3]; exact hx.slotMapped i hi
  · rw [h18]; exact (hx.rtAt.2.2.1 _ malloc_mem).1.1 i hi
  · rw [h19]; exact (hx.rtAt.2.2.1 _ calloc_mem).1.1 i hi
  · rw [h20]; exact (hx.rtAt.2.2.1 _ free_mem).1.1 i hi
  · rw [h21]; exact hx.stackMapped (hx.frameByte hi).2.1

/-- **What a callee does, from the function's call**: memory changed in its footprint `Rc`, the
runtime's memory at the entry, what was not data memory or the callee's stack; the callee-saved
registers kept, and the mapped memory but for bytes of the footprint that were the runtime's or not
data memory at the entry. -/
theorem Ok.callEff (hx : Ok x) {A : Cut2} (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs)
    (hborn : A.born = []) (hB : BaseG x g) {S : SState} {st1 st2 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr - 8#64)
    {Rc : BitVec 64 → Prop} (hframe : SameOutside st1.data.dmem st2.data.dmem Rc)
    (hregs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hkept : KeptOff (fun a ↦ Rc a ∧ (x.σ0.own a ∨ Unm x.m0 a)) st1.data.dmem st2.data.dmem)
    (hRc : ∀ a, Rc a → x.σ0.own a ∨ Unm x.m0 a ∨ (st1.data.dmem.get? a).isNone ∨
      scratch st1.data x.S' a)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p [] Rc st1.data st2.data (rtRel x.σ0.own) := by
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  have rc : ∀ a, Rc a → x.Out a ∨ Unm x.m0 a := fun a h ↦ by
    rcases hRc a h with h | h | h | h
    · exact .inl (.inr h)
    · exact .inr h
    · exact (Tramp.own_or_unm hk1 h).imp_left .inr
    · exact .inl (.inl (hx.calleeStack hr h))
  refine ⟨hframe.mono fun a h ↦ .inr (.inl h), rc, fun r b n hb i hi hrc ↦ ?_,
    hkept.map_rt (f := fun R a ↦ Rc a ∧ (R a ∨ Unm x.m0 a)) fun _ h ↦ h, hregs⟩
  have hout := hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil)
  rcases rc _ hrc with h | h
  · exact hout i hi h
  · unfold Unm at h
    have := hx.regionMapped hrs hB hb hi
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Host] in
/-- The footprint of a call into the runtime, as `Ok.callEff` asks for it. -/
theorem rtFoot {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    {G : BitVec 64 → Prop} (hG : ∀ p, G p → x.σ0.own p ∨ Unm x.m0 p) {d1 : MachineData}
    {a : BitVec 64} (h : σ.own a ∨ scratch d1 x.S' a ∨ G a ∨ (d1.dmem.get? a).isNone) :
    x.σ0.own a ∨ Unm x.m0 a ∨ (d1.dmem.get? a).isNone ∨ scratch d1 x.S' a := by
  rcases h with h | h | h | h
  · exact (hown a h).elim .inl fun h ↦ .inr (.inl h)
  · exact .inr (.inr (.inr h))
  · rcases hG a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

omit [Host] in
/-- What a call into the runtime at `σ` may unmap, as `Ok.callEff` asks for it: the runtime's bytes and
those of `Gr`, which the call was given (`G`). -/
theorem rtKept {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    {G Gr : BitVec 64 → Prop} {Q N : BitVec 64 → Prop} {d d' : DataMem}
    (h : KeptOff (fun p ↦ σ.own p ∨ Gr p) d d')
    (hGr : ∀ p, Gr p → G p ∧ (x.σ0.own p ∨ Unm x.m0 p) := by exact fun _ h ↦ h.elim) :
    KeptOff (fun a ↦ (σ.own a ∨ Q a ∨ G a ∨ N a) ∧ (x.σ0.own a ∨ Unm x.m0 a)) d d' :=
  fun p hp ↦ h p fun h' ↦ hp (h'.elim (fun h ↦ ⟨.inl h, hown p h⟩) fun h ↦
    ⟨.inr (.inr (.inl (hGr p h).1)), (hGr p h).2⟩)

/-! ## The runtime and the live blocks -/

/-- **The runtime survives a leaf's writes**, in the frame's region. -/
theorem rtNow_leaf (hx : Ok x) (hrs : c.rs = rs) (h21 : g 21 = x.fr - 8#64)
    (hA : At2 k x.m0 48 Out H c P g st (rtRel x.σ0.own)) {S : SState} {st1 : MachineState}
    (hm : Match (c.envAt k g st.data) S st1.data)
    (hW : SameOutside st.data.dmem st1.data.dmem (InLim (c.envAt k g st.data) [(6, 0, 1256)]))
    {bs : List (BitVec 64 × Nat)} (hrt : RtNow x bs st.data.dmem) : RtNow x bs st1.data.dmem :=
  hrt.keep (hm.kept_ro hA.wf) hW fun _ h ↦ hx.stackOff (hx.limFrame hrs h21 h)

/-- **A byte of a live block is no write of a leaf**: not in the frame's region. -/
theorem Ok.blockNotLeaf (hx : Ok x) (hrs : c.rs = rs) {d : MachineData} (h21 : g 21 = x.fr - 8#64)
    {bs : List (BitVec 64 × Nat)} {d' : DataMem} (hrt : RtNow x bs d') {b : BitVec 64 × Nat}
    (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ InLim (c.envAt k g d) [(6, 0, 1256)] p :=
  fun h ↦ (hx.blockByte hrt hb hp).2 (hx.limFrame hrs h21 h)

/-- **A byte of a live block is no write of a call into the runtime**: at a call from the frame,
the runtime at `σ` with the function's blocks `bs`, a byte of one of them that is not in `G` is not
in the call's footprint (the runtime's memory, the callee's stack, `G`, what was not data memory). -/
theorem Ok.blockNotCall (hx : Ok x) {bs : List (BitVec 64 × Nat)} {d1 : MachineData}
    {σ : RtState} (hrt : RtAt x.rt σ d1.dmem) (hlive : σ.live = bs ++ x.σ0.live)
    (hborn : ∀ b ∈ bs, ∀ i < b.2,
      x.σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (b.1 + BitVec.ofNat 64 i))
    (hr : rspOf d1 = x.fr - 8#64) {G : BitVec 64 → Prop} {b : BitVec 64 × Nat} (hb : b ∈ bs)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) (hG : ¬ G p) :
    ¬ (σ.own p ∨ scratch d1 x.S' p ∨ G p ∨ (d1.dmem.get? p).isNone) := by
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  have hbl : b ∈ σ.live := by rw [hlive]; exact List.mem_append_left _ hb
  rintro (h | h | h | h)
  · exact hrt.2.1.1 b hbl j hj h
  · have hs := hx.calleeRet hr (a := b.1 + BitVec.ofNat 64 j) (by
      simp only [scratch, scratchRet, InRange] at h ⊢; omega)
    rcases hborn b hb j hj with h' | h'
    · exact (hx.stackOff hs).1 h'
    · exact (hx.stackOff hs).2.1 h'
  · exact hG h
  · have := (hrt.2.1.2.2 b hbl).1 j hj
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
