module

public import ProverX64V3Clmul.Whir.Project.Body.Fill
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.Project.Mem
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `__rust_alloc` with the alignment 8: a jump to `malloc`

`rust_alloc_jump`: called by a function of the claim for `8` bytes or more with the alignment `8`, it comes to `malloc` with the same size, stack, memory and callee-saved registers.
-/

namespace ProverX64V3Clmul.Whir.Project.RustAlloc

open ProverX64V3Clmul.Whir.Project.Body
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

set_option Elab.async false

@[expose] public section

def La : Walk.Lay where
  F := 16
  ro := [(18, 8)]
  labs := [(gotLabel "malloc", 1)]
  words := [⟨0, 16, 8, .var 16⟩, ⟨1, 0, 8, .label "malloc"⟩]

def a0 : Cut2 := La.cut 0 [] [] [] [(.rsp, .ptr 0 16), (.rdi, .var 5), (.rsi, .lit 8), (.rbx, .var 1), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14), (.r15, .var 15)] []

sym_walk wA := run Isa.RustcRustAlloc.code [(7, 10)] [10] a0.i a0.S

/-- What a call of `__rust_alloc` leaves of a walk's state: the callee-saved registers, RSP and RDI. -/
def calm (S : SState) : SState := { S with
  regs := S.regs.zipIdx.map fun p ↦ if p.2 ∈ [1, 5, 6, 7, 12, 13, 14, 15] then p.1 else none
  flags := { cf := none, zf := none, sf := none, of := none }
  vregs := [] }

end

public section

theorem long_eval [Kraken.Labels] {E : Env} (h : 8 ≤ (E.vars 5).toNat) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rax) (.lit 1)) (.bin .merge .W8 (.reg .rcx)
      (.ite (.or (.cmp .ult .W64 (.lit 8) (.var 5)) (.cmp .eq .W64 (.lit 8) (.var 5))) (.lit 1) (.lit 0)))) (.lit 0)).eval E = false := by
  have e : (SBool.or (.cmp .ult .W64 (.lit 8) (.var 5)) (.cmp .eq .W64 (.lit 8) (.var 5))).eval E = true := by
    rw [nb_eval _ (by num_simp; omega)]; num_simp; rw [Bool.or_eq_true]; exact Or.imp decide_eq_true decide_eq_true (by omega : 8 < _ ∨ 8 = _)
  have k : (Sym.ite (.or (.cmp .ult .W64 (.lit 8) (.var 5)) (.cmp .eq .W64 (.lit 8) (.var 5))) (.lit 1) (.lit 0)).eval E = BitVec.ofNat 64 1 := by
    show (if SBool.eval E _ = true then _ else _) = _; exact ite_eq_left e
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1)) (BinOp.apply .merge .W8 _ (Sym.eval E (.ite _ _ _)))) (BitVec.ofNat 64 0) = false
  rw [k]
  simp only [BinOp.apply, CmpOp.apply, low, ext, Width.bits, setWidth_replaceLow]
  decide

theorem wA_regs : ∀ r : Reg64, r.idx ∈ [1, 5, 6, 7, 12, 13, 14, 15] → ∃ v, a0.S.reg r = some v ∧ wA.S0.reg r = some v := by
  intro r hr
  cases r <;> first | exact absurd hr (by decide) | exact ⟨_, rfl, by decide +kernel⟩
theorem wA_mem : wA.S0.mem = [] := by decide +kernel

/-- **A walk's state after a call of `__rust_alloc`**, by what the call leaves. -/
theorem calm_match [Kraken.Labels] {E : Env} {S : SState} {m m' : MachineData} (h : Match E S m) (h1 : m'.dmem = m.dmem) (h2 : m'.df = m.df)
    (h3 : ∀ r, r.idx ∈ [1, 5, 6, 7, 12, 13, 14, 15] → m'.regs.get64 r = m.regs.get64 r) : Match E (calm S) m' where
  regs := fun r v hr ↦ by
    have : (if r.idx ∈ [1, 5, 6, 7, 12, 13, 14, 15] then S.reg r else none) = some v := by
      rw [← hr]
      simp only [SState.reg, calm, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
      cases S.regs[r.idx]? <;> simp
    split at this
    · rename_i hi; rw [h3 r hi]; exact h.regs r v this
    · cases this
  flags := ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  regions := h.regions
  mem := by rw [h1]; exact h.mem
  labels := h.labels
  bounds := h.bounds
  aliases := h.aliases
  outside := by rw [h1]; exact h.outside
  known := h.known
  roRegions := h.roRegions
  vregs := fun _ _ h ↦ by cases h
  df := h2.trans h.df

variable [Host] {x : Fx} {k ka : Nat} {new : List (BitVec 64 × Nat)} {m : MachineData}

/-- **The jump to `malloc`.** -/
theorem rust_alloc_jump (hx : Ok x) (hS : 16 + x.F ≤ x.S1) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F)
    (hgot : In x.Rd (gotAddr "malloc") 8 ∧ W8 m.dmem (gotAddr "malloc") (Kraken.label! "malloc").toBitVec) (hpl : Placed Isa.RustcRustAlloc.code ka)
    (hsi : NativeRustcX64.reg m .rsi = 8) (hdi : 8 ≤ (NativeRustcX64.reg m .rdi).toNat) :
    Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ st'.pc = Kraken.Labels.label! "malloc" ∧ st'.data.dmem = m.dmem ∧ st'.data.df = m.df ∧
      ∀ r, r.idx ∈ [1, 5, 6, 7, 12, 13, 14, 15] → st'.data.regs.get64 r = m.regs.get64 r) ⟨m, Host.addrOf ka⟩ := by
  have hxs : Ok (x.sub m 16 fun _ ↦ False) := hx.callSub hp hr hS (by decide) (by simp)
  have hps : Hp (x.sub m 16 fun _ ↦ False) new m := Hp.callSub hx hp hr (by simp)
  have hb : (a0.envAt ka (g0 (x.sub m 16 fun _ ↦ False) fun _ ↦ gotAddr "malloc") m).base 1 = gotAddr "malloc" := rs_base (p := (18, 8)) rfl
  have hA : HAt (x.sub m 16 fun _ ↦ False) ka a0 new (fun _ _ ↦ True) (g0 (x.sub m 16 fun _ ↦ False) fun _ ↦ gotAddr "malloc") ⟨m, Host.addrOf ka⟩ := by
    refine .enter hxs hps ((La.cut_shape _ _ _ _ _ _ _ _ _).regs (by rfl) (by simp [La]) (by simp [La]) hxs hps (fun p hp ↦ ?_) (by simp) (by simp) List.Pairwise.nil (by simp)) rfl rfl
      (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) trivial
    · obtain rfl : p = (18, 8) := by simpa [La] using hp
      exact hgot.1
    · simp only [a0, Lay.cut, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr hsi)
      all_goals exact .inr (.inl rfl)
    · simp only [a0, Lay.cut, La, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact .inl rfl
      · refine .inr fun i hi ↦ ?_
        show m.dmem.get? ((a0.envAt ka _ m).base 1 + _) = _
        rw [hb, Nat.zero_add]; exact hgot.2 i hi
    · simp only [a0, Lay.cut, La, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hb
  refine hA.walk hxs hpl wA ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · exact absurd ((long_eval (E := a0.envAt ka (g0 (x.sub m 16 fun _ ↦ False) fun _ ↦ gotAddr "malloc") m) hdi).symm.trans hl.2.1.1) (by decide)
  · obtain ⟨hm, -, hpc⟩ := hl
    refine ⟨hpc, ?_, hm.df, fun r hr ↦ ?_⟩
    · exact hm.dmem_eq_ro hA.at2.wf wA_mem
    · obtain ⟨v, h1, h2⟩ := wA_regs r hr
      exact (hm.regs r v h2).trans (hA.reg h1).symm

end

end ProverX64V3Clmul.Whir.Project.RustAlloc
