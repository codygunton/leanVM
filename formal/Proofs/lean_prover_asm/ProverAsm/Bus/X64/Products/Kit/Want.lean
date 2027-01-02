module

public import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Heavy

/-!
# A walk by what is wanted of its leaves

`walkOk code jt cuts A ws` checks that each leaf of the walk from the cut `A` is one of the wants `ws`: its stop, some of its conditions, the values of registers and words, and the ranges that it writes. So a stage
names only what its proof reads, and the leaves themselves are in no statement. `want_walk` gives each want's facts (`Got`).
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText

@[expose] public section

/-- **What is wanted of a leaf.** A `dead` one is a path that the proof refutes by its conditions, and nothing else is asked of it. -/
structure Want where
  dead : Bool := false
  /-- Whether the path ends at a call, with the return address pushed. -/
  call : Bool := false
  stop : Option Stop := none
  conds : List (SBool × Bool) := []
  regs : List (Reg64 × Sym) := []
  /-- The ranges of the frame, and of the other regions, that the path writes. -/
  wr : List (Nat × Nat) := []
  wrR : List (Nat × Nat × Nat) := []
  /-- Words that the path leaves: the frame's, and those of other regions. -/
  words : List (Nat × Sym) := []
  wordsR : List (Nat × Nat × Sym) := []

/-- The offset of RSP in the frame's region. -/
def Want.sp (w : Want) : Nat := if w.call then 0 else 8

/-- The ranges that the path writes, as `writesWithin` takes them. -/
def Want.lims (w : Want) : List (Nat × Nat × Nat) := (if w.call then [(0, 0, 8)] else []) ++ (w.wr.map fun p ↦ (0, p.1 + 8, p.2 + 8)) ++ w.wrR

/-- The leaf is the wanted one. -/
def Want.ok (A : Cut2) (w : Want) (lf : Leaf) : Bool :=
  (match w.stop with | none => true | some s => decide (lf.stop = s)) && w.conds.all (fun c ↦ lf.conds.contains c) &&
    (w.dead || (lf.S.reg .rsp == some (.ptr 0 (w.sp : Nat)) && w.regs.all (fun p ↦ lf.S.reg p.1 == some p.2) && writesWithin lf.S w.lims && (w.words.all fun x ↦ hasWord A lf.S 0 (x.1 + 8) x.2) &&
      w.wordsR.all fun x ↦ hasWord A lf.S x.1 x.2.1 x.2.2))

/-- A call returns to the cut's `ret`. -/
def retOk (ret : Nat) : Stop → Bool
  | .call _ i => decide (i = ret)
  | .callAt _ i => decide (i = ret)
  | _ => true

/-- The wants' ranges lie in their regions. -/
def Want.fits (A : Cut2) (w : Want) : Bool :=
  (w.wr.all fun p ↦ Nat.ble p.2 3072) && w.wrR.all fun p ↦ decide (p.1 ≠ 0) && Nat.ble p.2.2 (sizeAt A.toCut p.1)

/-- **Each leaf of the walk is a wanted one.** -/
def walkOk (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) (A : Cut2) (ws : List Want) : Bool :=
  (match run code jt cuts A.i A.S with
    | some lv => lv.all fun lf ↦ retOk A.ret lf.stop && ws.any fun w ↦ w.ok A lf
    | none => false) && ws.all fun w ↦ w.fits A

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (W : List (BitVec 64 × Nat)) (m0 : MachineData)
  (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat))

/-- **What the state `st'` has at the end of the path `w`** that started in `m` at the cut `A`. -/
structure Got (A : Cut2) (g : Nat → BitVec 64) (k : Nat) (m : MachineData) (w : Want) (st' : MachineState) : Prop where
  stop : ∀ s, w.stop = some s → s.Ok (A.envAt k g m) k st'
  conds : AllOf (fun c ↦ c.1.eval (A.envAt k g m) = c.2) w.conds
  live : w.dead = false → KeptAt rt S σ T pool wp tb cell sc (if w.call then depth m0 + 8 else depth m0) blocks W m0 σ' lines' own st'.data ∧ FrSame m0 w.wr m.dmem st'.data.dmem ∧
    (∀ q, ¬ scratchRet m0 S q → (∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → st'.data.dmem.get? q = m.dmem.get? q) ∧
    AllOf (fun p ↦ reg st'.data p.1 = p.2.eval (A.envAt k g m)) w.regs ∧ AllOf (fun x ↦ WordAt st'.data.dmem (gf m0 x.1) 8 (x.2.eval (A.envAt k g m)).toNat) w.words ∧
    AllOf (fun x ↦ ∀ b n, (A.regions g)[x.1]? = some (b, n) → WordAt st'.data.dmem (b + BitVec.ofNat 64 x.2.1) 8 (x.2.2.eval (A.envAt k g m)).toNat) w.wordsR

end

end

public section

/-- The ranges that the wants write besides the frame lie in their regions. -/
theorem walkOk_fits {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {A : Cut2} {ws : List Want} (h : walkOk code jt cuts A ws = true) {g : Nat → BitVec 64} :
    ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n := fun w hw p hp b n hb ↦ by
  unfold walkOk at h
  have hf := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 w hw
  simp only [Want.fits, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at hf
  have h9 := (hf.2 p hp).2
  rw [Cut.regions_get] at hb
  unfold sizeAt at h9
  cases hc : A.rs[p.1]? with
  | none => rw [hc] at hb; cases hb
  | some v => rw [hc] at hb h9; cases hb; exact h9

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)}

/-- **The walk from a cut, by its wants.** -/
theorem want_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hown : ∀ w ∈ ws, ∀ p ∈ w.wrR, ∀ b n, (A.regions g)[p.1]? = some (b, n) → ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q) (hs : Reaches s0 st)
    {R : MachineState → Prop} (cont : AllOf (fun w ↦ ∀ st', Got rt S σ T pool wp tb cell sc blocks W m0 σ' lines' own A g k st.data w st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') ws) :
    Eventually (step1 Host.exe) R st := by
  unfold walkOk at hw
  rw [Bool.and_eq_true] at hw
  obtain ⟨hw, hfit⟩ := hw
  cases hlv : run code jt cuts A.i A.S with
  | none => rw [hlv] at hw; cases hw
  | some lv =>
  rw [hlv] at hw
  have hw := List.all_eq_true.mp hw
  have cont : ∀ w ∈ ws, _ := fun w hw ↦ mem_of_allOf cont hw
  refine tmpl_walk H h hpl hlv hrs hr hp hpc hregs hwords hlab hal hv hb (allOf_of_forall fun lf hlf ↦ ?_) hs (allOf_of_forall fun lf hlf st' hl hs' ↦ ?_)
  · have := (Bool.and_eq_true _ _ ▸ hw lf hlf).1
    revert this
    cases lf.stop <;> intro this
    all_goals first | trivial | (show (Host.addrOf (k + A.ret)).toBitVec = _; rw [← of_decide_eq_true this])
  obtain ⟨w, hwm, hok⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ ▸ hw lf hlf).2
  have hf := List.all_eq_true.mp hfit w hwm
  simp only [Want.fits, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at hf
  simp only [Want.ok, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  refine cont w hwm st' ⟨fun s hs ↦ ?_, allOf_of_forall fun c hc ↦ mem_of_allOf hl.2.1 (h2 c hc), fun hd ↦ ?_⟩ hs'
  · rw [hs] at h1
    rw [← of_decide_eq_true h1]
    exact hl.2.2
  obtain ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩ := h3.resolve_left (by rw [hd]; exact Bool.false_ne_true)
  have key := tmpl_leaf H h hrs hr hp hl h4 (f' := if w.call then depth m0 + 8 else depth m0) (by unfold Want.sp; split <;> omega) h6 fun p hp' ↦ ?_
  · obtain ⟨k1, k2, k3⟩ := key
    refine ⟨k1, fun i hi hq ↦ k2 i hi fun r hr' ↦ ?_, fun q hq hn ↦ k3 q hq fun p hp' h0 b n hb' ↦ ?_, allOf_of_forall fun p hp' ↦ tmpl_reg hl (h5 p hp'), allOf_of_forall fun x hx ↦ tmpl_word H hrs hl (h7 x hx),
      allOf_of_forall fun x hx b n hb' ↦ leaf_word hl.1 (h8 x hx) hb'⟩
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hr'
      obtain ⟨hp', h0⟩ := List.mem_filter.mp hp'
      have h0 := beq_iff_eq.mp h0
      rcases List.mem_append.mp hp' with hp' | hp'
      · rcases List.mem_append.mp hp' with hp' | hp'
        · split at hp'
          · rw [List.mem_singleton.mp hp']; exact .inr (Nat.zero_le _)
          · cases hp'
        · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hp'
          exact hq p' hp2
      · exact absurd h0 (hf.2 p hp').1
    · rcases List.mem_append.mp hp' with hp' | hp'
      · rcases List.mem_append.mp hp' with hp' | hp'
        · split at hp'
          · rw [List.mem_singleton.mp hp'] at h0; exact absurd rfl h0
          · cases hp'
        · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hp'
          exact absurd rfl h0
      · exact hn p hp' b n hb'
  · rcases List.mem_append.mp hp' with hp' | hp'
    · rcases List.mem_append.mp hp' with hp' | hp'
      · split at hp'
        · rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩
        · cases hp'
      · obtain ⟨p', hp2, rfl⟩ := List.mem_map.mp hp'
        exact .inl ⟨rfl, Nat.add_le_add_right (hf.1 p' hp2) 8⟩
    · refine .inr ⟨(hf.2 p hp').1, fun b n hb' ↦ ⟨?_, hown w hwm p hp' b n hb'⟩⟩
      have h9 := (hf.2 p hp').2
      rw [Cut.regions_get] at hb'
      unfold sizeAt at h9
      cases hc : A.rs[p.1]? with
      | none => rw [hc] at hb'; cases hb'
      | some v => rw [hc] at hb' h9; cases hb'; exact h9

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.want_walk
