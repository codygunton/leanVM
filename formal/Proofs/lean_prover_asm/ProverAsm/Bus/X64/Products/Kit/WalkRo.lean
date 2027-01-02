module

public import ProverAsm.Bus.X64.Products.Kit.Want
import ProverAsm.Heavy

/-!
# A walk whose read-only regions may overlap

`want_walk` of `Kit/Want.lean` asks that the regions of a template are apart. The function's constants are not known to be: a linker may lay one in another. Here the walk asks only that the environment is well formed (`want_walk_wf`), which holds if each region that the code may
write is apart from the others (`ro_wf`).
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {rs : List (BitVec 64 × Nat)}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {lines : Nat → BitVec 64 × Nat} {st' : MachineState} {f' : Nat}
include H

/-- **The environment of a template is well formed** if of two of its regions both are only read or they are apart. -/
theorem ro_wf (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : ∀ i j (hi : i < j) (hj : j < rs.length), (i + 1 ∈ A.ro ∧ j + 1 ∈ A.ro) ∨ Apart rs[i].1 rs[i].2 rs[j].1 rs[j].2) : (A.envAt k g st.data).WFRo := by
  have hb : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (A.envAt k g st.data).regions[r]? = some (b, n) → (frameReg m0 :: rs)[r]? = some (b, n) := fun h ↦ by rw [← hrs]; exact h
  have hall : ∀ r ∈ frameReg m0 :: rs, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r h1 ↦ by
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact ⟨frameReg_map H h, frameReg_wrap H⟩
    · exact ⟨(hr r h1).map, (hr r h1).noWrap⟩
  have key : ∀ {r r' : Nat} {b b' : BitVec 64} {n n' : Nat}, r < r' → (r ∉ A.ro ∨ r' ∉ A.ro) → (frameReg m0 :: rs)[r]? = some (b, n) → (frameReg m0 :: rs)[r']? = some (b', n') → Apart b n b' n' := fun {r r' b b' n n'} hl hro h1 h2 ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, r' = j + 1 := ⟨r' - 1, by omega⟩
    rw [List.getElem?_cons_succ] at h2
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
    cases r with
    | zero =>
      cases h1
      exact frameReg_apart H (hr _ (List.mem_of_getElem? h2))
    | succ i =>
      rw [List.getElem?_cons_succ] at h1
      obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
      have := (hp i j (by omega) l2).resolve_left fun h ↦ hro.elim (· h.1) (· h.2)
      rw [e1, e2] at this
      exact this
  refine ⟨fun r b n h1 ↦ (hall _ (List.mem_of_getElem? (hb h1))).2, fun r b n h1 ↦ (hall _ (List.mem_of_getElem? (hb h1))).1, fun r r' b b' n n' hnr hne h1 h2 ↦ ?_⟩
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact key hl (.inl hnr) (hb h1) (hb h2)
  · have := key hl (.inr hnr) (hb h2) (hb h1)
    exact this.symm

/-- `tmpl_leaf`, from a well-formed environment. -/
theorem tmpl_leaf_wf (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) (hrs : A.regions g = frameReg m0 :: rs)
    (hwf : (A.envAt k g st.data).WFRo) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {o : Nat}
    (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = depth m0 + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRegions rw q ∨ InRegions own q)) :
    KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st'.data ∧ FrSame m0 (frOf lim) st.data.dmem st'.data.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) →
        st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hb : (A.regions g)[0]? = some (frameReg m0) := by rw [hrs]; rfl
  have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 f' := by
    have h0 : rspOf st'.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ hsp
    have h1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
      show (((A.regions g)[0]?).map (·.1)).getD 0 = _
      rw [hb]
      rfl
    have h2 := H.rsp
    have h3 := H.base_nat
    have h4 := H.room
    have h5 := H.depth
    rw [h0, h1, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, H.sub (by omega)]
    omega
  exact leaf_keep H h (env := A.envAt k g st.data) rfl rfl hwf hb hl.1 hrsp hw hlim

end

/-- **A walk, by what its paths are wanted to have**, from a well-formed environment. -/
theorem want_walk_wf (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {ws : List Want} (hw : walkOk code jt cuts A ws = true) (hrs : A.regions g = frameReg m0 :: rs)
    (hwf : (A.envAt k g st.data).WFRo) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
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
  refine walk_step hpl hlv hpc hwf (Cut2.match_of hregs (fun w hw i hi ↦ by
    have := hwords w hw i hi
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this) hlab hal hv hb) (allOf_of_forall fun lf hlf ↦ ?_) hs (allOf_of_forall fun lf hlf st' hl hs' ↦ ?_)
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
  have key := tmpl_leaf_wf H h hrs hwf hl h4 (f' := if w.call then depth m0 + 8 else depth m0) (by unfold Want.sp; split <;> omega) h6 fun p hp' ↦ ?_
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

#guard_axioms ProverAsm.Bus.X64.Products.Kit.want_walk_wf
#guard_axioms ProverAsm.Bus.X64.Products.Kit.ro_wf
