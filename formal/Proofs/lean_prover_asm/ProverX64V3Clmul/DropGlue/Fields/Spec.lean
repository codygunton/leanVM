module

public import ProverX64V3Clmul.DropGlue.Fields.Kit

/-!
# The drop glue of a value made of `Vec`s: the contract

`Fn` is such a drop: its code, its frame, and its parts in the order in which it frees them. `Fn.Ok` is the kernel's check of its blocks, one `decide` for each function. `Fn.spec`: then it meets the one contract `GlueSpecH`, with
the addresses, the reads and the condition that its parts give (`Fn.free`, `Fn.reads`, `Fn.okAt`): it gives back the blocks at those addresses and no other, leaves the hole alone, and no run of it stops.
`Fn.enter` is the prologue alone, for a drop with other parts.
-/

namespace ProverX64V3Clmul.DropGlue.Fields

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (Runs)
open ProverX64V3Clmul.DropGlue.Obj (sl sl_len sl_in kRegs eS)

@[expose] public section

/-- **A part of a drop**: a `Vec` field, its test of `w` directives; a `Vec` field of an enum's variant, the tag at `t`; the elements of a `Vec`; the buffer of this `Vec`, its offset `o`. -/
inductive Part
  | vec (f : Fld) (w : Nat := 3)
  | tag (t : Nat) (f : Fld)
  | rows (R : Rows)
  | buf (o : Nat)
  deriving DecidableEq

/-- The addresses that it frees, in order. -/
def Part.free (d : DataMem) (a : BitVec 64) : Part → List (BitVec 64)
  | .vec f _ => f.free d a
  | .tag t f => tagFree t f d a
  | .rows R => R.free d a
  | .buf o => vecFree d (a + BitVec.ofNat 64 o)

/-- What it reads in the value's blocks: the elements. -/
def Part.reads (d : DataMem) (a : BitVec 64) : Part → List HeapBlock
  | .rows R => if fieldOf d (a + BitVec.ofNat 64 R.o) 2 = 0 then [] else [(ptrOf d (a + BitVec.ofNat 64 R.o) 1, R.sz * fieldOf d (a + BitVec.ofNat 64 R.o) 2)]
  | _ => []

/-- A `Vec` whose elements it drops has no more of them than its capacity. -/
def Part.ok (d : DataMem) (a : BitVec 64) : Part → Prop
  | .rows R => VecOk d (a + BitVec.ofNat 64 R.o)
  | _ => True

/-- **A drop**: its code and entry, its frame, the value's bytes `N`, the register `rT` of the value and `rB` of a buffer, its parts. -/
structure Fn where
  code : List Directive
  entry : Label
  F : Fr
  N : Nat
  rT : Reg64
  rB : Reg64
  ps : List Part

def Fn.free (f : Fn) (d : DataMem) (a : BitVec 64) : List (BitVec 64) := f.ps.flatMap (Part.free d a)
def Fn.reads (f : Fn) (d : DataMem) (a : BitVec 64) : List HeapBlock := f.ps.flatMap (Part.reads d a)
def Fn.okAt (f : Fn) (d : DataMem) (a : BitVec 64) : Prop := ∀ p ∈ f.ps, p.ok d a

/-- **The contract of a drop `f`.** -/
abbrev Fn.Spec [Host] (f : Fn) (rt : Runtime) (S : Nat) : Prop := GlueSpecH f.entry f.N f.okAt f.free f.reads rt S

/-- The value's register. -/
abbrev oR (rT : Reg64) : List (Reg64 × Sym) := [(rT, .ptr 1 0)]

/-- The registers known at the first test, RDI as well. -/
abbrev oF (rT : Reg64) (fst : Bool) : List (Reg64 × Sym) := if fst then [(rT, .ptr 1 0), (.rdi, .ptr 1 0)] else oR rT

/-- **The parts' blocks** from `q`: whether the part is the first (`fst`), and the offset of the `Vec` whose elements were the part before (`last`). `n`: the directives of each end. -/
def PChk (code : List Directive) (F : Fr) (N n : Nat) (rT rB : Reg64) : List Part → (q : Nat) → (fst : Bool) → (last : Option Nat) → Prop
  | [], _, _, _ => False
  | .vec f w :: ps, q, fst, _ =>
    if ps = [] then EndChk code F N (oF rT fst) (oR rT) f q w n (.load 1 (f.o + 8) 8)
    else FldChk code F N (oF rT fst) (oR rT) f q w (.load 1 (f.o + 8) 8) (q + w + 2) false ∧ PChk code F N n rT rB ps (q + w + 2) false none
  | .tag t f :: ps, q, _, _ => TagChk code F N (oR rT) t f q ∧ PChk code F N n rT rB ps (q + 11) false none
  | .buf o :: ps, q, fst, last =>
    (last = some o ∧ rB ∈ cs) ∧ if ps = [] then EndChk code F N (oF rT fst) (oR rT) ⟨o, false⟩ q 3 n (.reg rB)
    else FldChk code F N (oF rT fst) (oR rT) ⟨o, false⟩ q 3 (.reg rB) (q + 5) false ∧ PChk code F N n rT rB ps (q + 5) false none
  | .rows R :: ps, q, fst, _ => ps.head? = some (.buf R.o) ∧ RowsChk code F N rT rB (oF rT fst) q R ∧ PChk code F N n rT rB ps (R.e q) false (some R.o)

instance decP (code : List Directive) (F : Fr) (N n : Nat) (rT rB : Reg64) : (ps : List Part) → (q : Nat) → (fst : Bool) → (last : Option Nat) → Decidable (PChk code F N n rT rB ps q fst last)
  | [], _, _, _ => isFalse id
  | .vec _ w :: ps, q, _, _ =>
    have := decP code F N n rT rB ps (q + w + 2) false none
    inferInstanceAs (Decidable (if ps = [] then _ else _))
  | .tag _ _ :: ps, q, _, _ =>
    have := decP code F N n rT rB ps (q + 11) false none
    inferInstanceAs (Decidable (_ ∧ _))
  | .buf _ :: ps, q, _, _ =>
    have := decP code F N n rT rB ps (q + 5) false none
    inferInstanceAs (Decidable (_ ∧ if ps = [] then _ else _))
  | .rows R :: ps, q, _, _ =>
    have := decP code F N n rT rB ps (R.e q) false (some R.o)
    have : Decidable (ps.head? = some (.buf R.o)) := inferInstance
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The directives of the prologue, and of each end: the pushes or pops, and two more. -/
abbrev Fn.n (f : Fn) : Nat := f.F.P / 8 + 2

/-- **The prologue**: the pushes, the value in `rT`. -/
abbrev Fn.Ent (f : Fn) : Prop :=
  Runs (sl f.code 0 f.n) (eS f.F f.N) fun S' x ↦ x = .fall ∧ (∀ x ∈ f.F.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ f.F.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg f.rT = some (.ptr 1 0) ∧ S'.reg .rdi = some (.ptr 1 0) ∧ ∀ r ∈ kRegs f.F, S'.reg r = some (.reg r)

/-- The entry's label, the frame and the value. -/
abbrev Fn.Head (f : Fn) : Prop :=
  f.code[0]? = some (.label f.entry) ∧ (∀ x ∈ f.F.saved, 8 + f.F.L ≤ x.2 ∧ x.2 + 8 ≤ f.F.P + 8) ∧ f.F.L ≤ f.F.P ∧ f.F.P % 16 = 8 ∧ 0 < f.N ∧ f.n ≤ f.code.length ∧ f.rT ∈ cs

/-- **The check of a drop.** -/
abbrev Fn.Ok (f : Fn) : Prop :=
  f.Head ∧ f.Ent ∧ PChk f.code f.F f.N f.n f.rT f.rB f.ps f.n true none

end

public section

variable [Host] {code : List Directive} {F : Fr} {N k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {A : List (BitVec 64)} {bl : List Blk} {m0 mp : MachineData} {n : Nat} {rT rB : Reg64}

omit [Host] in
theorem oR_regs [Kraken.Labels] {m : MachineData} (h : m.regs.get64 rT = reg m0 .rdi) : Regs F m0 (reg m0 .rdi) N (oR rT) m := fun y hy m' ret ↦ by
  rw [List.mem_singleton.mp hy]
  exact h.trans (BitVec.add_zero _).symm

omit [Host] in
theorem oF_regs [Kraken.Labels] {m : MachineData} {fst : Bool} (h : m.regs.get64 rT = reg m0 .rdi) (h' : fst = true → m.regs.get64 .rdi = reg m0 .rdi) : Regs F m0 (reg m0 .rdi) N (oF rT fst) m := by
  cases fst
  · exact oR_regs h
  · intro y hy m' ret
    simp only [oF, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact h.trans (BitVec.add_zero _).symm
    · exact (h' rfl).trans (BitVec.add_zero _).symm

/-- **The parts**, one after the other, to the return. -/
theorem Cx.parts (C : Cx code F N k rt S Sf σ A bl m0 mp) (hT : rT ∈ cs) : ∀ (ps : List Part) (q : Nat) (fst : Bool) (last : Option Nat) (pre : List (BitVec 64)) (st : MachineState),
    PChk code F N n rT rB ps q fst last → Inv F rt S σ bl m0 mp pre.length st → st.data.regs.get64 rT = reg m0 .rdi → (fst = true → st.data.regs.get64 .rdi = reg m0 .rdi) →
    (∀ o, last = some o → st.data.regs.get64 rB = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1) → pre ++ ps.flatMap (Part.free m0.dmem (reg m0 .rdi)) = A →
    (∀ p ∈ ps, p.ok m0.dmem (reg m0 .rdi)) → (∀ r ∈ ps.flatMap (Part.reads m0.dmem (reg m0 .rdi)), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) → st.pc = Host.addrOf (k + q) →
    Eventually (step1 Host.exe) (Done F rt S σ bl m0) st := by
  have hcs : ∀ y ∈ oR rT, y.1 ∈ cs := fun y hy ↦ by rw [List.mem_singleton.mp hy]; exact hT
  have hld : ∀ {o : Nat} {st : MachineState} {n : Nat}, Inv F rt S σ bl m0 mp n st → o + 16 ≤ N → ∀ m : MachineData, m.dmem = st.data.dmem → (∀ r ∈ cs, m.regs.get64 r = st.data.regs.get64 r) → ∀ ret,
      (Sym.load 1 (o + 8) 8).eval (E F m0 m (reg m0 .rdi) N ret) = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1 := fun {o st n} I ho m hm _ ret ↦ by
    have hA1 : Area F m0 (⟨m, 0⟩ : MachineState).data.dmem (reg m0 .rdi) N := by rw [hm]; exact C.obj I
    exact hA1.field (o := o) (i := 1) ho ret
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ h; exact h.elim
  | cons p ps ih =>
  intro q fst last pre st h I hr hrd hB hpre hok hreads hpc
  have hoR := oR_regs (F := F) (N := N) hr
  have hoF := oF_regs (F := F) (N := N) hr hrd
  have hok' : ∀ p ∈ ps, p.ok m0.dmem (reg m0 .rdi) := fun p hp ↦ hok p (List.mem_cons_of_mem _ hp)
  rw [List.flatMap_cons] at hpre hreads
  have hreads' : ∀ r ∈ ps.flatMap (Part.reads m0.dmem (reg m0 .rdi)), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2 := fun r hr ↦ hreads r (List.mem_append_right _ hr)
  cases p with
  | vec f w =>
    unfold PChk at h
    by_cases hps : ps = []
    · subst hps
      rw [ite_eq_left rfl] at h
      exact C.fin I h hoF hoR hcs (hld I h.1.2.2.2.2) (by rw [← hpre, List.flatMap_nil, List.append_nil]; rfl) hpc
    · rw [ite_eq_right hps] at h
      rw [← List.append_assoc] at hpre
      refine C.fld I h.1 (C.obj I) (fun st' I' ↦ C.obj I') hoF hoR hcs (hld I h.1.2.2.2.1) ⟨_, hpre⟩ hpc fun st1 I1 kp hpc1 ↦ ?_
      exact ih _ false none _ st1 h.2 I1 ((kp _ hT).trans hr) (fun h ↦ by cases h) (fun _ h ↦ by cases h) hpre hok' hreads' hpc1
  | tag t f =>
    unfold PChk at h
    rw [← List.append_assoc] at hpre
    refine C.tag I h.1 hoR hcs ⟨_, hpre⟩ hpc fun st1 I1 kp hpc1 ↦ ?_
    exact ih _ false none _ st1 h.2 I1 ((kp _ hT).trans hr) (fun h ↦ by cases h) (fun _ h ↦ by cases h) hpre hok' hreads' hpc1
  | buf o =>
    unfold PChk at h
    obtain ⟨⟨hl, hBc⟩, h⟩ := h
    have hfr : Part.free m0.dmem (reg m0 .rdi) (.buf o) = Fld.free ⟨o, false⟩ m0.dmem (reg m0 .rdi) := by simp only [Part.free, Fld.free, Bool.false_eq_true, ite_false]
    rw [hfr] at hpre
    have hv : ∀ m : MachineData, m.dmem = st.data.dmem → (∀ r ∈ cs, m.regs.get64 r = st.data.regs.get64 r) → ∀ ret, (Sym.reg rB).eval (E F m0 m (reg m0 .rdi) N ret) = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 1 :=
      fun m _ hm _ ↦ (hm _ hBc).trans (hB o hl)
    by_cases hps : ps = []
    · subst hps
      rw [ite_eq_left rfl] at h
      exact C.fin (f := ⟨o, false⟩) I h hoF hoR hcs hv (by rw [← hpre, List.flatMap_nil, List.append_nil]) hpc
    · rw [ite_eq_right hps] at h
      rw [← List.append_assoc] at hpre
      refine C.fld (f := ⟨o, false⟩) I h.1 (C.obj I) (fun st' I' ↦ C.obj I') hoF hoR hcs hv ⟨_, hpre⟩ hpc fun st1 I1 kp hpc1 ↦ ?_
      exact ih _ false none _ st1 h.2 I1 ((kp _ hT).trans hr) (fun h ↦ by cases h) (fun _ h ↦ by cases h) hpre hok' hreads' hpc1
  | rows W =>
    unfold PChk at h
    obtain ⟨hh, h1, h2⟩ := h
    obtain ⟨ps', rfl⟩ : ∃ ps', ps = .buf W.o :: ps' := by
      cases ps with
      | nil => cases hh
      | cons a l => exact ⟨l, by rw [List.head?_cons, Option.some.injEq] at hh; rw [hh]⟩
    rw [← List.append_assoc] at hpre
    refine C.rows h1 I hr hoF (hok _ List.mem_cons_self) (fun hne ↦ ?_) ⟨ps'.flatMap (Part.free m0.dmem (reg m0 .rdi)), ?_⟩ hpc fun st1 I1 hr1 hB1 hpc1 ↦ ?_
    · exact hreads (ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 1, W.sz * fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 2) (List.mem_append_left _ (by rw [Part.reads, ite_eq_right hne]; exact List.mem_singleton_self _))
    · rw [← hpre, List.flatMap_cons, List.append_assoc]; rfl
    · exact ih _ false (some W.o) _ st1 h2 I1 hr1 (fun h ↦ by cases h) (fun o h ↦ by cases h; exact hB1) hpre hok' hreads' hpc1

/-- **A contract from the run after the prologue** of `f`, whatever the parts after it are. -/
theorem Fn.enter {f : Fn} (h : f.Head ∧ f.Ent) {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List HeapBlock}
    (hp : Placed f.code k) (hfree : FreeSpec rt Sf) (hS : Sf + f.F.P + 8 ≤ S)
    (body : ∀ {σ : RtState} {A : List (BitVec 64)} {bl : List Blk} {m0 mp : MachineData} {st : MachineState}, Cx f.code f.F f.N k rt (S - (f.F.P + 8)) Sf σ A bl m0 mp →
      free m0.dmem (reg m0 .rdi) = A → ok m0.dmem (reg m0 .rdi) → (∀ r ∈ reads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) →
      Inv f.F rt (S - (f.F.P + 8)) σ bl m0 mp ([] : List (BitVec 64)).length st → st.data.regs.get64 f.rT = reg m0 .rdi → st.data.regs.get64 .rdi = reg m0 .rdi →
      st.pc = Host.addrOf (k + f.n) → Eventually (step1 Host.exe) (Done f.F rt (S - (f.F.P + 8)) σ bl m0) st) : GlueSpecH f.entry f.N ok free reads rt S := by
  intro σ bl m0 ⟨hok, hpre, hdf, hobj, hga, hmap, hnd, hlive, hbl, hreads⟩
  obtain ⟨⟨l0, hsv, hL, hal, hN, hlen, hT⟩, S1, x, hx, rfl, hfind, hwr, hrsp1, hrT1, hrdi1, hk1⟩ := h
  have eS' : S - (f.F.P + 8) + f.F.P + 8 = S := by omega
  obtain ⟨hm, hnw, hown⟩ := hobj _ List.mem_cons_self
  have V : Pre f.F rt (S - (f.F.P + 8)) σ [(reg m0 .rdi, f.N)] bl m0 :=
    { ok := ⟨hsv, hL⟩
      pre := by rw [eS']; exact hpre
      df := hdf
      obj := fun o ho ↦ by
        rw [List.mem_singleton] at ho
        subst ho
        exact ⟨hm, hnw, fun i hi ↦ by rw [eS']; exact hown i hi, hga _ List.mem_cons_self⟩
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS']; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  have hLe : Left σ bl [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Left.of_kept fun _ h ↦ h
  have hTa := V.area_obj hLe (List.mem_singleton_self _) (show Within (reg m0 .rdi) f.N (reg m0 .rdi) f.N from ⟨Nat.le_refl _, Nat.le_refl _⟩) hN
  have hwf : (Obj.eEnv f.F f.N m0).WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped hLe, V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match (Obj.eEnv f.F f.N m0) (eS f.F f.N) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, f.N)]) (f.F.P + 8) 0).trans (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  rw [hp.label l0]
  have hlen' : 0 + f.n ≤ f.code.length := by omega
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done f.F rt (S - (f.F.P + 8)) σ bl m0) ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
    obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
    unfold Shim.Drop.Post at hpost
    rw [eS'] at hpost
    exact .done _ ⟨hpc, hrsp, hpost, hd.hole⟩
  refine exec_then (R := Done f.F rt (S - (f.F.P + 8)) σ bl m0) (sl_in hp hlen' (by unfold Fn.n; omega)) hx hwf (fun _ h ↦ by cases h) hm0 fun st1 hm1 hpc1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have hdf1 : st1.data.df = m0.df := hm1.df.trans hm0.df.symm
  simp only [PcOk] at hpc1
  rw [sl_len hlen', Nat.add_assoc] at hpc1
  have C : Cx f.code f.F f.N k rt (S - (f.F.P + 8)) Sf σ (free m0.dmem (reg m0 .rdi)) bl m0 st1.data := ⟨hp, hfree, by omega, hN, V, P, hmap, fun b hb ↦ (hlive b hb).2, hal⟩
  exact body C rfl hok hreads
    ⟨⟨P.rsp, hdf1.trans V.df.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩, fun r hr ↦ by rw [hm1.regs r _ (hk1 r hr)]; rfl⟩
    (by rw [hm1.regs _ _ hrT1]; exact BitVec.add_zero _) (by rw [hm1.regs _ _ hrdi1]; exact BitVec.add_zero _) (by rw [hpc1, Nat.zero_add])

/-- **A drop that passes the check meets its contract**, placed at `k`, with `free`'s contract and the drop's own bytes of stack above `free`'s. -/
theorem Fn.spec {f : Fn} (h : f.Ok) (hp : Placed f.code k) (hfree : FreeSpec rt Sf) (hS : Sf + f.F.P + 8 ≤ S) : f.Spec rt S :=
  Fn.enter ⟨h.1, h.2.1⟩ hp hfree hS fun C hA hok hreads I hr hrd hpc ↦
    C.parts (rB := f.rB) h.1.2.2.2.2.2.2 f.ps f.n true none [] _ h.2.2 I hr (fun _ ↦ hrd) (fun _ h ↦ by cases h) hA hok hreads hpc

end

#guard_axioms Fn.spec

end ProverX64V3Clmul.DropGlue.Fields
