module

public import ProverAsm.Bus.X64.Table.Jobs.Tabs
public import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Whir.Slots.Seg
public meta import ProverAsm.Bus.X64.Table.Jobs.Tabs

/-!
# The job of `table_sumcheck::fold_and_message`: one vector folded

`fold_vec`: the stretch from `.LBB358_55` folds the vector at R11 in place: lane by lane it becomes `p + (p + q) · r`, with `q` the vector at RBP and `r` the
one at R9.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT redT limb limbN sumE den_addT den_redT limb_add)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- The stretch: the frame, the table, and the three vectors. -/
def vp : Ph where
  sizes := [2088, 32, 192, 192, 192]
  ro := [1, 3, 4]
  labels := [(tblL, 1)]
  words := tblWords
  regs := [(.rsp, .ptr 0 8), (.r11, .ptr 2 0), (.rbp, .ptr 3 0), (.r9, .ptr 4 0)]
  bounds := [alignFact 1 32, alignFact 2 32, alignFact 3 32, alignFact 4 32]
  keep := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r12, .r13, .r14, .r15]
  lim := [(0, 56, 216), (0, 456, 680), (2, 0, 192)]

/-- Lane `l` of the three vectors is element `3 l`, `3 l + 1`, `3 l + 2`. -/
def vecT0 : Tab := vecTab 2 0 (3 * ·) ++ vecTab 3 0 (3 * · + 1) ++ vecTab 4 0 (3 * · + 2)

def vecV1 : List RegMm := [.mm0, .mm3, .mm9, .mm13, .mm14, .mm15]

def vecL1 : List Loc := (vecV1.flatMap fun r ↦ (List.range 4).map (.vr r ·)) ++
  ([144, 176, 48, 80, 112, 448, 576, 608, 640, 544, 512, 480].flatMap fun o ↦ (List.range 4).map fun j ↦ .mem 0 (8 + o + 8 * j))

/-- The folded vector. -/
def vecT1 : Tab := vecTabT 2 0 fun l c ↦ addT (nmT (3 * (3 * l) + c)) (redT [3 * l, 3 * l + 1] [3 * l + 2] c)

def vecChain : Option Tab := (vp.segT code 860 951 [] vecV1 vecL1 vecT0).bind (vp.segT code 951 1030 vecV1 [] (vecT1.map (·.1)))

end

theorem vecChain_ok : vecChain.any (sameT · vecT1) = true := by heavy_decide

public section

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {p q r : BitVec 64} {fp fq fr : Nat → F192}

/-- **One vector folded.** -/
theorem fold_vec (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : Good x) (hf : x.fsz = 2080) (htb : TblIn x)
    (hk : Kept x.m0.dmem st.data.dmem) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (hpc : st.pc = Host.addrOf (k + 860))
    (hsp : rspOf st.data = rspOf x.m0 - 2072#64) (h11 : reg st.data .r11 = p) (hbp : reg st.data .rbp = q) (h9 : reg st.data .r9 = r)
    (ap : p.toNat % 32 = 0) (aq : q.toNat % 32 = 0) (ar : r.toNat % 32 = 0) (oP : WObj x p 192) (oQ : Obj x q 192) (oR : Obj x r 192)
    (vP : VecW st.data.dmem p fp) (vQ : VecW st.data.dmem q fq) (vR : VecW st.data.dmem r fr) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1030)) [] [(56, 216), (456, 680)] (InRange p 192) st st' →
      VecW st'.data.dmem p (fun l ↦ (fp l).add (mul ((fp l).add (fq l)) (fr l))) → Eventually tr R st') : Eventually tr R st := by
  let bs : List (BitVec 64 × Nat) := [(rspOf x.m0 - 2080#64, 2088), ((Kraken.label! tblL).toBitVec, 32), (p, 192), (q, 192), (r, 192)]
  have hr : Rgs x vp bs := by
    refine ⟨by rw [hf]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; first | exact htb.obj | exact oQ | exact oR) | exact absurd hro (by decide)
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; exact oP) | exact absurd (by decide) hro
    · have hi : i < 5 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 5 := (List.getElem?_eq_some_iff.1 hb').1
      have e : ∀ j, j < 5 → 0 < j → j ∉ vp.ro → j = 2 := fun j _ _ hn ↦ by interval_cases j <;> first | rfl | exact absurd (by decide) hn
      exact absurd ((e i hi h0 hro).trans (e i' hi' h0' hro').symm) hne
  have hwf := hr.wf h hk
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  let el : Nat → F192 := fun i ↦ if i % 3 = 0 then fp (i / 3) else if i % 3 = 1 then fq (i / 3) else fr (i / 3)
  have e0 : ∀ l, el (3 * l) = fp l := fun l ↦ by simp [el]
  have e1 : ∀ l, el (3 * l + 1) = fq l := fun l ↦ by simp [el, show (3 * l + 1) % 3 = 1 by omega, show (3 * l + 1) / 3 = l by omega]
  have e2 : ∀ l, el (3 * l + 2) = fr l := fun l ↦ by simp [el, show (3 * l + 2) % 3 = 2 by omega, show (3 * l + 2) / 3 = l by omega]
  have hS : PSt vp bs k 860 st.data [] (limbN el) vecT0 st := by
    refine hr.start h hk hpc ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (htb.words rfl hR) (fun _ hm ↦ by cases hm) ?_
    · simp only [vp, List.mem_singleton, forall_eq]; rfl
    · simp only [vp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨hsp.trans ?_, h11.trans ?_, hbp.trans ?_, h9.trans ?_⟩
      · show _ = rspOf x.m0 - 2080#64 + 8#64
        bv_omega
      all_goals exact (BitVec.add_zero _).symm
    · simp only [vp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨align32 rfl htb.al, align32 rfl ap, align32 rfl aq, align32 rfl ar⟩
    · intro e he
      simp only [vecT0, List.mem_append] at he
      rcases he with (he | he) | he
      · exact vec_tab hwf (r := 2) (n := 192) rfl (by decide) ((o0 p).symm ▸ vP) (fun l _ ↦ e0 l) e he
      · exact vec_tab hwf (r := 3) (n := 192) rfl (by decide) ((o0 q).symm ▸ vQ) (fun l _ ↦ e1 l) e he
      · exact vec_tab hwf (r := 4) (n := 192) rfl (by decide) ((o0 r).symm ▸ vR) (fun l _ ↦ e2 l) e he
  obtain ⟨t2, hc, hs⟩ := any_some vecChain_ok
  obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 hc
  refine hS.seg hlift hp (hr.inB h) h1 fun st1 s1 ↦ s1.seg hlift hp (hr.inB h) h2 fun st2 s2 ↦ cont st2 (hr.did h hS s2 (by decide) (by decide) ?_) ?_
  · simp only [vp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
    intro _ a n hb u h3 h4
    cases hb
    unfold InRange
    bv_omega
  · have := vecW_of_tab (o := 0) (f := fun l ↦ (fp l).add (mul ((fp l).add (fq l)) (fr l))) s2.wf (r := 2) (n := 192) rfl (by decide) (s2.toKept0.same_tab hs).tab fun l hl c hc ↦ by
      rw [den_addT, den_nmT, den_redT _ _ hc, limb_add]
      have z : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
      simp only [sumE, List.foldr, e0, e1, e2, z]
      unfold limbN
      rw [show (3 * (3 * l) + c) / 3 = 3 * l by omega, show (3 * (3 * l) + c) % 3 = c by omega, e0]
    rwa [o0] at this

end

end ProverAsm.Bus.X64.Table.Fold
