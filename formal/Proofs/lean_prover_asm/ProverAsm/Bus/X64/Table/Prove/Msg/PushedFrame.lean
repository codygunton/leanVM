module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.BodyKit.Pushed
import ProverAsm.Heavy

/-!
# Walks of a body with two words pushed

- `pushed_frame`: a walk that pushes two words, writes the frame and calls.
- `popped_walk`: a walk from a state with two words still pushed, which takes them from the stack.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

public section

section
variable [A : LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {C : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk that pushes two words, writes the ranges `L` of the frame, and calls**, from a template whose one region is the wider area. -/
theorem pushed_frame {L : List (Nat × Nat)} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hS : LocalArea.bytes + 176 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data)
    {code : List Directive} (hpl : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lf : Leaf} (hw : run code jt cuts C.i C.S = some [lf]) (hrs : C.regions g = @frameReg (wide A) m0 :: [])
    (hpc : st.pc = Host.addrOf (k + C.i)) (hregs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.eval (C.envAt k g st.data))
    (hwords : ∀ w ∈ C.words, ByteWord st.data.dmem ((C.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (C.envAt k g st.data))) (h0 : C.labels = [] ∧ C.aliases = [] ∧ C.vregs = [] ∧ C.bounds = [])
    (hret : lf.stop.RetOk (C.envAt k g st.data) k) (hs : Reaches s0 st) (hsp : lf.S.reg .rsp = some (.ptr 0 48)) (hwr : writesWithin lf.S ((0, 48, 72) :: L.map fun r ↦ (0, r.1 + 72, r.2 + 72)) = true) (hL : ∀ r ∈ L, r.2 ≤ LocalArea.bytes)
    (cont : ∀ st1, lf.Holds (C.envAt k g st.data) k st1 → Reaches s0 st1 → KeptAt rt S σ T pool wp tb cell sc (depth m0 + 24) blocks W m0 σ' lines' own st1.data → FrSame m0 L st.data.dmem st1.data.dmem →
      (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  have Hw := H.wide hS
  have kw := kept_wide H (by omega) h
  have h1 := H.rsp
  have h3 := H.depth
  obtain ⟨e1, e2, e3, e4⟩ := h0
  have nil : ∀ {α : Type} {l : List α} {Q : α → Prop}, l = [] → ∀ x ∈ l, Q x := fun e x hx ↦ by rw [e] at hx; cases hx
  have dw := depth_wide (A := A) m0
  have hsub := H.sub (n := depth m0 + 24) (by omega)
  let _ : LocalArea := BodyKit.wide A
  refine tmpl_walk Hw h hpl hw hrs (fun _ h ↦ by cases h) trivial hpc hregs hwords (nil e1) (nil e2) (nil e3) (nil e4) ⟨hret, trivial⟩ hs ⟨fun st1 hl r1 ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 (@depth A m0 + 24) := by
    have e : rspOf st1.data = (frameReg m0).1 + BitVec.ofNat 64 48 := hl.1.regs .rsp _ hsp |>.trans (by
      show (((C.regions g)[0]?).map (·.1)).getD 0 + _ = _
      rw [hrs]
      rfl)
    have h5 := Hw.base_nat
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by show (frameBase m0).toNat + 48 < _; rw [h5]; omega), show (frameReg m0).1 = frameBase m0 from rfl, h5, hsub]
    omega
  obtain ⟨a1, a2, a3⟩ := leaf_keep Hw kw (env := C.envAt k g st.data) rfl rfl (tmpl_wf Hw h hrs (fun _ h ↦ by cases h) trivial) (by rw [show (C.envAt k g st.data).regions = C.regions g from rfl, hrs]; rfl) hl.1 hrsp hwr fun p hp ↦ .inl (by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, by show 72 ≤ A.bytes + 64 + 8; omega⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, by have : r.2 ≤ A.bytes := hL r hr; show r.2 + 72 ≤ A.bytes + 64 + 8; omega⟩)
  refine cont st1 hl r1 a1 (fun i hi hr ↦ ?_) fun q hq ↦ a3 q hq fun p hp hne ↦ absurd (by
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
      rfl) hne
  have e : gf m0 (i + 64) = @gf A m0 i := by
    have x1 : gf m0 (i + 64) = (frameReg m0).1 + BitVec.ofNat 64 (i + 64 + 8) := (Hw.slot (i + 64)).symm
    rw [x1]
    exact wide_base (A := A) H i
  have := a2 (i + 64) (by show i + 64 < A.bytes + 64; exact Nat.add_lt_add_right hi 64) fun r hr' ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
    rcases List.mem_cons.mp (List.mem_filter.mp hp).1 with rfl | hp
    · exact .inr (by simp only; omega)
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hp
      have := hr r hm
      simp only
      omega
  rw [e] at this
  exact this

end

section
variable [LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

/-- **A walk from a state with two words still pushed**, whose leaves write the frame alone. At each leaf: what the cut keeps, the frame but for the leaf's ranges, and all memory off the stack as before. -/
theorem popped_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 16) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietLeaf lf.S o lim = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st1.data → FrSame m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  refine tmpl_walk H h hpl hw hrs hr hp hpc hregs hwords hlab hal hv hb hret hs (allOf_imp (fun lf hc st1 hl hs1 ↦ ?_) lv cont)
  · obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
    simp only [QuietLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ok1, ok2, ok3⟩ := hok
    have hlim : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, Nat.le_add_left _ _⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
    have g1 := H.rsp
    have g2 := H.room
    have g3 := H.depth
    have kd : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own { st.data with regs := st.data.regs.set64 .rsp (rspOf m0 - BitVec.ofNat 64 (depth m0)) } :=
      h.congr H (by omega) (by show (st.data.regs.set64 .rsp _).get64 .rsp = _; exact get64_set64_self _ _ _) rfl fun _ ↦ rfl
    have hsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 f' := by
      have h0 : rspOf st1.data = (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) := hl.1.regs .rsp _ ok1
      have h1 : (A.envAt k g st.data).base 0 = frameBase m0 := by
        show (((A.regions g)[0]?).map (·.1)).getD 0 = _
        rw [hrs]
        rfl
      have h3 := H.base_nat
      rw [h0, h1, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3, H.sub (by omega)]
      omega
    obtain ⟨h1, h2, h3⟩ := leaf_keep H kd (env := A.envAt k g st.data) rfl rfl (tmpl_wf H h hrs hr hp) (by rw [show (A.envAt k g st.data).regions = A.regions g from rfl, hrs]; rfl) hl.1 hsp ok2 fun p hp ↦ .inl (hlim p hp)
    change FrSame m0 ((0, 0) :: frOf (lim.map _)) _ _ at h2
    rw [frOf_map] at h2
    replace h2 : FrSame m0 lim st.data.dmem st1.data.dmem := fun i hi hr ↦ h2 i hi fun r hm ↦ (List.mem_cons.mp hm).elim (fun e ↦ e ▸ .inr (Nat.zero_le _)) (hr r)
    exact hc st1 hl hs1 h1 h2 fun q hq ↦ h3 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne

end

end

#guard_axioms pushed_frame
#guard_axioms popped_walk

end ProverAsm.Bus.X64.BodyKit
