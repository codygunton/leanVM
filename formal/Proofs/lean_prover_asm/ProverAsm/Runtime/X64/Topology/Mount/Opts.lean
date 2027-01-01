module

public import ProverAsm.Runtime.X64.Topology.Mount.Rear
import all ProverAsm.Runtime.X64.Topology.Mount.Walks
import all ProverAsm.Runtime.X64.Topology.Mount.ScanWalks

/-!
# `find_mountpoint`: `cpu` among the options

From `612`, a line of the type `cgroup`: the code goes through the options, `N` bytes from `O` of the text, from one
comma to the next (`at619`), and goes on at `687` if one of them is `cpu`; else back to the loop over the lines.
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet ProverAsm.Runtime.Topo.PerfCores
open NativeRustcX64.Sym hiding toNat_sub_of_le bytesOf
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FindMountpoint (code jumpTargets)

@[expose] public section

/-- `cpu`. -/
abbrev cpu : List UInt8 := [99, 112, 117]

/-- The words of the mount's root: its length and address; and of the read position. -/
abbrev exR (w : W) (q : BitVec 64) (s2 s3 : Nat) : List (Nat × BitVec 64) :=
  [(600, BitVec.ofNat 64 (s3 - (s2 + 1))), (536, q + BitVec.ofNat 64 (s2 + 1)), (576, BitVec.ofNat 64 w.P)]

/-- With the options' words. -/
abbrev exB (w : W) (q : BitVec 64) (s2 s3 O N : Nat) : List (Nat × BitVec 64) :=
  (568, BitVec.ofNat 64 N) :: (560, q + BitVec.ofNat 64 O) :: exR w q s2 s3

/-- With the words of an option from `a` on: how much is left, and where it starts. -/
abbrev exC (w : W) (q : BitVec 64) (s2 s3 O N a : Nat) : List (Nat × BitVec 64) :=
  (400, BitVec.ofNat 64 (N - a)) :: (544, BitVec.ofNat 64 a) :: exB w q s2 s3 O N

end

public section

section
variable [Host] {rt : Runtime} {Rt : Retries rt} {M : MountInfo rt} {S S0 k : Nat} {σ0 σ : RtState}
  {tb e : BitVec 64} {R : List Blk} {m0 : MachineData} {w : W} {i s2 s3 s4 O N : Nat} {T : List UInt8}
  {st : MachineState}

/-- **From `677`**: what is behind the last comma. -/
theorem at677 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap) {a : Nat}
    (hO : O + N = T.length) (ha : a ≤ N) (h : An M S σ0 R m0 8 σ w (exC w (w.p + BitVec.ofNat 64 i) s2 s3 O N a)
      (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st.data) (hf : Free T 44 (O + a) T.length)
    (hpc : st.pc = Host.addrOf (k + 677)) (back : BackTo M S k σ0 R m0 σ w i T)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 687) → cpu ∈ splitByte 44 (part T (O + a) T.length) →
      An M S σ0 R m0 8 σ w (exR w (w.p + BitVec.ofNat 64 i) s2 s3) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T
        st'.data → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  refine Fm.stepS (ex' := exB w (w.p + BitVec.ofNat 64 i) s2 s3 O N ++ core m0 w) (j := 685) c.hp w677 c.he c.hS' h.fm
    (h.fm.rt_slot c.he (by simp [runtimeSyms])) hpc rfl [(0, 0, 8)] (by decide +kernel) rfl
    (fun q hq ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) rfl ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact back st1 l.pc ((l.hm.regs .rcx _ rfl).trans (h.load (by simp)))
      ((h.leaf hw hT l (d := 8) (rg' := [(.rbx, _)]) rfl rfl rfl (by simp)).sub (fun _ h ↦ nomatch h) fun _ h ↦ h)
  · have h3 : N - a = 3 := by
      have h1 := of_decide_eq_true (eq64.symm.trans (of_not_f l.hc.1))
      exact ofNat_inj' ((h.load (o := 400) (by simp)).symm.trans h1) (by omega) (by decide)
    have e1 : (Sym.bin .add .W64 (.load 0 560 8) (.load 0 544 8)).eval
        (fenv m0 [] [(gotAddr "bcmp", 8)] st.data (Host.addrOf (k + 685)).toBitVec) =
        w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (O + a) := ptrv2 (h.load (by simp)) (h.load (by simp))
    refine (h.leaf hw hT l (d := 0) rfl rfl rfl fun _ h ↦ h).bcmp c hw hT (j := 685) l.pc
      (l := ".Lanon.d74135bdccc798679365a46b1d65ca28.90") (cs := cpu) (own_img (by decide +kernel)) (by decide +kernel)
      (a := O + a) (show O + a + 3 ≤ _ by omega) ((l.hm.regs .rdi _ rfl).trans e1) (l.hm.regs .rsi _ rfl)
      (l.hm.regs .rdx _ rfl) rfl rfl fun st2 p2 h2 r2 ↦ ?_
    refine Fm.step0 (ex' := exR w (w.p + BitVec.ofNat 64 i) s2 s3 ++ core m0 w) (j := 0) c.hp w685 c.he c.hS' h2.fm p2
      rfl [] (by decide +kernel) rfl (fun q hq ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) rfl
      ⟨fun st3 l3 ↦ ?_, fun st3 l3 ↦ ?_, trivial⟩
    · exact back st3 l3.pc ((l3.hm.regs .rcx _ rfl).trans (h2.load (by simp)))
        ((h2.leaf hw hT l3 (d := 8) (rg' := [(.rbx, _)]) rfl rfl rfl (by simp)).sub (fun _ h ↦ nomatch h) fun _ h ↦ h)
    · have h5 := r2.mp (of_decide_eq_true (zero32.symm.trans (of_not_f l3.hc.1)))
      refine cont st3 l3.pc ?_ (h2.leaf hw hT l3 (d := 8) rfl rfl rfl fun _ h ↦ h)
      rw [split_none hf, ← show O + a + cpu.length = T.length from by show O + a + 3 = _; omega, h5]
      exact List.mem_singleton_self _

/-- **From `619`**: the options from `a` on, behind a comma or the first. -/
theorem at619 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (hO : O + N = T.length) (back : BackTo M S k σ0 R m0 σ w i T)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 687) → cpu ∈ splitByte 44 (part T O T.length) →
      An M S σ0 R m0 8 σ w (exR w (w.p + BitVec.ofNat 64 i) s2 s3) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T
        st'.data → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') {a : Nat} (ha : a ≤ N)
    (hin : cpu ∈ splitByte 44 (part T (O + a) T.length) → cpu ∈ splitByte 44 (part T O T.length))
    (h : An M S σ0 R m0 8 σ w ((496, BitVec.ofNat 64 a) :: exB w (w.p + BitVec.ofNat 64 i) s2 s3 O N)
      (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st.data) (hpc : st.pc = Host.addrOf (k + 619)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  induction hd : N - a using Nat.strongRecOn generalizing a st with
  | _ d ih =>
  subst hd
  have hcap := h.cap_lt
  have e1 : ∀ ret, (Sym.load 0 568 8).eval (fenv m0 [] [] st.data ret) = BitVec.ofNat 64 N := fun ret ↦
    h.load (by simp)
  have e2 : ∀ ret, (Sym.load 0 496 8).eval (fenv m0 [] [] st.data ret) = BitVec.ofNat 64 a := fun ret ↦
    h.load (by simp)
  refine Fm.step0 (ex' := exB w (w.p + BitVec.ofNat 64 i) s2 s3 O N ++ core m0 w) (j := 0) c.hp w619 c.he c.hS' h.fm
    hpc rfl [(0, 400, 408), (0, 544, 552)] (by decide +kernel) rfl (fun q hq ↦ List.mem_cons_of_mem _ hq) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · have h1 := of_decide_eq_true (ult64.symm.trans l.hc.1)
    rw [e1, e2, nlit (by omega), nlit (by omega)] at h1
    omega
  have h1 := (((h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h).addReg (r := .r14)
    ((l.hm.regs .r14 _ rfl).trans (e2 _))).add (l.word 544 _ (by decide) rfl (e2 _))).add
    (l.word 400 _ (by decide) rfl (subv (e1 _) (e2 _) ha))
  replace e1 : ∀ Rs ret, (Sym.load 0 568 8).eval (fenv m0 [] Rs st1.data ret) = BitVec.ofNat 64 N := fun _ ret ↦
    h1.load (by simp)
  have e3 : ∀ ret, (Sym.load 0 560 8).eval (fenv m0 [] [] st1.data ret) = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 O :=
    fun ret ↦ h1.load (by simp)
  have e4 : reg st1.data .r14 = BitVec.ofNat 64 a := h1.rv (r := .r14) (by simp)
  have v : ∀ ret, (Sym.bin .sub .W64 (.load 0 568 8) (.reg .r14)).eval (fenv m0 [] [] st1.data ret) =
      BitVec.ofNat 64 (N - a) := fun ret ↦ subv (e1 _ ret) e4 ha
  have u : ∀ ret, (Sym.bin .add .W64 (.load 0 560 8) (.reg .r14)).eval (fenv m0 [] [] st1.data ret) =
      w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (O + a) := fun ret ↦ ptrv2 (e3 ret) e4
  -- No comma is left.
  have fin : ∀ st2, st2.pc = Host.addrOf (k + 677) →
      An M S σ0 R m0 8 σ w (exC w (w.p + BitVec.ofNat 64 i) s2 s3 O N a)
        ((.r14, BitVec.ofNat 64 a) :: rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st2.data →
      Free T 44 (O + a) T.length → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st2 := fun st2 p2 h2 f2 ↦
    at677 c hw hT hO ha (h2.sub (fun q hq ↦ List.mem_append_left _ hq) fun q hq ↦ List.mem_cons_of_mem _ hq) f2 p2 back
      fun st3 p3 h3 h4 ↦ cont st3 p3 (hin h3) h4
  -- A comma, `r` bytes further.
  have found : ∀ st2 r, st2.pc = Host.addrOf (k + 656) →
      An M S σ0 R m0 8 σ w (exC w (w.p + BitVec.ofNat 64 i) s2 s3 O N a)
        ((.r14, BitVec.ofNat 64 a) :: rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T st2.data →
      reg st2.data .rcx = BitVec.ofNat 64 r → O + a + r < T.length → T[O + a + r]? = some 44 →
      Free T 44 (O + a) (O + a + r) → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st2 :=
    fun st2 r p2 h2 r2 h3 h4 h5 ↦ by
      have ht := h2.txt hT
      have hsl := h2.fm.rt_slot c.he (l := "bcmp") (by simp [runtimeSyms])
      have hnext : cpu ∈ splitByte 44 (part T (O + (a + r + 1)) T.length) → cpu ∈ splitByte 44 (part T O T.length) :=
        fun h6 ↦ hin (by
          rw [split_front (a := O + a) (s := O + a + r) (by omega) h3 h4 h5]
          exact List.mem_cons_of_mem _ (by rwa [show O + a + r + 1 = O + (a + r + 1) by omega]))
      obtain ⟨Rs, hRs⟩ : ∃ Rs : List Blk, Rs = [(gotAddr "bcmp", 8), (w.p + BitVec.ofNat 64 i +
        BitVec.ofNat 64 (O + a + r), 1)] := ⟨_, rfl⟩
      obtain ⟨env, henv⟩ : ∃ env, env = fenv m0 [] Rs st2.data (Host.addrOf (k + 674)).toBitVec := ⟨_, rfl⟩
      have er : ∀ r', env.regs r' = reg st2.data r' := fun r' ↦ by rw [henv]; rfl
      have f1 : (Sym.load 0 568 8).eval env = BitVec.ofNat 64 N := by rw [henv]; exact h2.load (by simp)
      have f2 : (Sym.load 0 560 8).eval env = w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 O := by
        rw [henv]; exact h2.load (by simp)
      have f3 : (Sym.load 0 544 8).eval env = BitVec.ofNat 64 a := by rw [henv]; exact h2.load (by simp)
      have f4 : env.regs .r14 = BitVec.ofNat 64 a := (er _).trans (h2.rv (r := .r14) (by simp))
      have v1 : (Sym.bin .add .W64 (.reg .rcx) (.reg .r14)).eval env = BitVec.ofNat 64 (a + r) := by
        exact Eq.trans (addv ((er _).trans r2) f4) (congrArg _ (Nat.add_comm _ _))
      have v2 : (Sym.bin .add .W64 (.bin .add .W64 (.reg .r14) (.reg .rcx)) (.lit 1)).eval env =
          BitVec.ofNat 64 (a + r + 1) := addv (addv f4 ((er _).trans r2)) rfl
      have v3 : (Sym.bin .add .W64 (.load 0 560 8) (.bin .add .W64 (.reg .rcx) (.reg .r14))).eval env =
          w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (O + a + r) := by rw [ptrv2 f2 v1, Nat.add_assoc]
      have v4 : (Sym.bin .add .W64 (.load 0 560 8) (.load 0 544 8)).eval env =
          w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (O + a) := ptrv2 f2 f3
      have v5 : (Sym.bin .sub .W64 (.bin .add .W64 (.reg .rcx) (.reg .r14)) (.load 0 544 8)).eval env =
          BitVec.ofNat 64 r := by rw [subv v1 f3 (by omega), Nat.add_sub_cancel_left]
      have d1 := dead_ge (env := env) (b := .load 0 568 8) v1 f1 (by omega) (by omega)
      have d2 : (SBool.not (.cmp .eq .W8 (.load 2 0 1) (.lit 44))).eval env ≠ true :=
        dead_byte (by decide) (by
          rw [henv, hRs, show (fenv m0 [] [(gotAddr "bcmp", 8), (w.p + BitVec.ofNat 64 i +
            BitVec.ofNat 64 (O + a + r), 1)] st2.data (Host.addrOf (k + 674)).toBitVec).base 2 =
            w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 (O + a + r) from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
            BitVec.add_zero]
          exact (ht.get h3).trans h4)
      have v3' : (Sym.bin .add .W64 (.load 0 560 8) (.bin .add .W64 (.reg .rcx) (.reg .r14))).eval env =
          env.base 2 := v3.trans (by rw [henv, hRs]; rfl)
      rw [henv] at d1 d2 v2 v3' v4 v5
      refine Fm.stepR (ex' := exB w (w.p + BitVec.ofNat 64 i) s2 s3 O N ++ core m0 w) (j := 674) c.hp w656 c.he c.hS'
        h2.fm Rs p2 rfl (by rw [hRs]; rfl) (by rw [hRs]; exact ⟨rfl, rfl, rfl, trivial⟩) (fun q hq ↦ by
          rw [hRs] at hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hsl.1
          · rw [addr_add]
            exact h2.fm.blkWin c.he An.memP (by decide) (by omega)) trivial ⟨by rw [hRs]; rfl, trivial⟩
        (fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; rw [hRs]; exact slot_kn hsl.2)
        ⟨alias0 v3', trivial⟩ [(0, 0, 8), (0, 496, 504)] (by decide +kernel) rfl
        (fun q hq ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)) rfl
        ⟨fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d1, fun _ l ↦ absurd l.hc.2.1 d2,
          fun _ l ↦ absurd l.hc.2.1 d2, fun st3 l3 ↦ ?_, fun st3 l3 ↦ ?_, trivial⟩
      · exact ih (N - (a + r + 1)) (by omega) (a := a + r + 1) (by omega) hnext
          ((h2.leaf hw hT l3 (d := 8) (rg' := rgS w (w.p + BitVec.ofNat 64 i) s3 s4) rfl rfl rfl
            fun q hq ↦ List.mem_cons_of_mem _ hq).add (l3.word 496 _ (by decide) rfl v2)) l3.pc rfl
      · have h6 : r = 3 := by
          have h7 := of_decide_eq_true (eq64.symm.trans (of_not_f l3.hc.1))
          exact ofNat_inj' (v5.symm.trans h7) (by omega) (by decide)
        subst h6
        refine ((h2.leaf hw hT l3 (d := 0) (rg' := rgS w (w.p + BitVec.ofNat 64 i) s3 s4) rfl rfl rfl
          fun q hq ↦ List.mem_cons_of_mem _ hq).add (l3.word 496 _ (by decide) rfl v2)).bcmp c hw hT (j := 674) l3.pc
          (l := ".Lanon.d74135bdccc798679365a46b1d65ca28.90") (cs := cpu) (own_img (by decide +kernel))
          (by decide +kernel) (a := O + a) (show O + a + 3 ≤ _ by omega) ((l3.hm.regs .rdi _ rfl).trans v4)
          (l3.hm.regs .rsi _ rfl) (l3.hm.regs .rdx _ rfl) rfl rfl fun st4 p4 h4' r4 ↦ ?_
        refine Fm.step0 (j := 0) c.hp w674 c.he c.hS' h4'.fm p4 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
          ⟨fun st5 l5 ↦ ?_, fun st5 l5 ↦ ?_, trivial⟩
        · exact ih (N - (a + 3 + 1)) (by omega) (a := a + 3 + 1) (by omega) hnext
            (h4'.leaf hw hT l5 (d := 8) rfl rfl rfl fun _ h ↦ h) l5.pc rfl
        · have h7 := r4.mp (of_decide_eq_true (zero32.symm.trans (of_not_f l5.hc.1)))
          refine cont st5 l5.pc (hin ?_) ((h4'.leaf hw hT l5 (d := 8) rfl rfl rfl fun _ h ↦ h).sub (fun q hq ↦
            List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
            fun _ h ↦ h)
          rw [split_front (a := O + a) (s := O + a + 3) (by omega) h3 h4 h5, ← h7]
          exact List.mem_cons_self
  refine Fm.step0 (j := 653) c.hp w633 c.he c.hS' h1.fm l.pc rfl [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h) rfl
    ⟨fun st2 l2 ↦ ?_, fun st2 l2 ↦ ?_, fun st2 l2 ↦ ?_, trivial⟩
  · have h16 := (ge16 (v _) (by omega)).2 l2.hc.1
    refine (h1.leaf hw hT l2 (d := 0) rfl rfl rfl fun _ h ↦ h).memchr c.hD.memchr c.he c.hS hw hT (j := 653) l2.pc
      (x := 44) (a := O + a) (by decide) (l2.hm.regs .rdi _ rfl) ((l2.hm.regs .rsi _ rfl).trans (u _))
      ((l2.hm.regs .rdx _ rfl).trans ((v _).trans (by rw [show N - a = T.length - (O + a) by omega]))) (by omega) rfl
          rfl
      (fun _ h ↦ .inr h) fun st3 p3 h3 hr ↦ ?_
    refine Fm.step0 (j := 0) c.hp w653 c.he c.hS' h3.fm p3 rfl [] (by decide +kernel) rfl (fun _ h ↦ h) rfl
      ⟨fun st4 l4 ↦ ?_, fun st4 l4 ↦ ?_, trivial⟩
    · rcases hr with ⟨-, r1⟩ | ⟨r1, -⟩
      · exact fin st4 l4.pc (h3.leaf hw hT l4 (d := 8) rfl rfl rfl fun _ h ↦ h) r1
      · exact absurd r1 (al0 l4.hc.1)
    · rcases hr with ⟨r1, -⟩ | ⟨-, r, r2, r3, r4, r5⟩
      · exact absurd r1 (al1 l4.hc.1)
      · exact found st4 r l4.pc (h3.leaf hw hT l4 (d := 8) rfl rfl rfl fun _ h ↦ h) ((l4.hm.regs .rcx _ rfl).trans r3)
          r2 r4 r5
  · have h2 : N = a := by
      have h3 := of_decide_eq_true (eq64.symm.trans l2.hc.1)
      exact ofNat_inj' ((e1 _ _).symm.trans (h3.trans e4)) (by omega) (by omega)
    exact fin st2 l2.pc (h1.leaf hw hT l2 (d := 8) rfl rfl rfl fun _ h ↦ h) (by
      rw [show T.length = O + a by omega]
      exact Free.nil)
  · have hne : N ≠ a := fun h0 ↦ of_ne l2.hc.1 ((e1 _ _).trans (by rw [h0]; exact e4.symm))
    have h2 := h1.leaf hw hT l2 (d := 8) rfl rfl rfl fun _ h ↦ h
    refine byte_loop c.hp s643 (A := .rsi) (I := .rcx) (N := .rdx) (x := 44) (f := 656) (g := 677) (by decide +kernel)
      (by decide) (a := O + a) ⟨Nat.le_refl T.length, by omega⟩ 0 st2 (h2.txt hT) ((l2.hm.regs .rsi _ rfl).trans (u _))
      (l2.hm.regs .rcx _ rfl)
      ((l2.hm.regs .rdx _ rfl).trans ((v _).trans (by rw [show N - a = T.length - (O + a) by omega]))) (by omega)
      Free.nil l2.pc (fun st3 r p3 hk r2 r3 r4 r5 ↦ ?_) fun st3 p3 hk f3 ↦ fin st3 p3 (h2.kp hk rfl rfl rfl) f3
    exact found st3 r p3 (h2.kp hk rfl rfl rfl) r3 r2 r4 r5

/-- **From `612`**: the type is compared; then the options. -/
theorem at612 (c : Cx Rt M S S0 k σ0 tb e R m0) (hw : w.Ok) (hT : i + T.length ≤ w.cap)
    (hO : O + N = T.length) (hs : s2 + 1 ≤ s3) (back : BackTo M S k σ0 R m0 σ w i T)
    (h : An M S σ0 R m0 8 σ w (exO w (w.p + BitVec.ofNat 64 i) s2 s3 O N) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T
      st.data) (hpc : st.pc = Host.addrOf (k + 612))
    (cont : ∀ st', (reg st.data .rax).setWidth 32 = 0 → st'.pc = Host.addrOf (k + 687) →
      cpu ∈ splitByte 44 (part T O T.length) →
      An M S σ0 R m0 8 σ w (exR w (w.p + BitVec.ofNat 64 i) s2 s3) (rgS w (w.p + BitVec.ofNat 64 i) s3 s4) i T
        st'.data → Eventually (step1 Host.exe) (Goal rt S σ0 m0) st') :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hcap := h.cap_lt
  refine Fm.step0 (ex' := [(568, BitVec.ofNat 64 N), (560, w.p + BitVec.ofNat 64 i + BitVec.ofNat 64 O),
      (576, BitVec.ofNat 64 w.P)] ++ core m0 w) (j := 0) c.hp w612 c.he c.hS' h.fm hpc rfl
    [(0, 496, 504), (0, 536, 544), (0, 600, 608)] (by decide +kernel) rfl (by simp) rfl
    ⟨fun st1 l ↦ ?_, fun st1 l ↦ ?_, trivial⟩
  · exact back st1 l.pc ((l.hm.regs .rcx _ rfl).trans (h.load (by simp)))
      ((h.leaf hw hT l (d := 8) (rg' := [(.rbx, _)]) rfl rfl rfl (by simp)).sub (fun _ h ↦ nomatch h) fun _ h ↦ h)
  · have hax : (reg st.data .rax).setWidth 32 = 0 := of_decide_eq_true (zero32.symm.trans (of_not_f l.hc.1))
    have e1 : (Sym.load 0 536 8).eval (fenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 (s2 + 1) := h.load (by simp)
    have h1 := ((((h.leaf hw hT l (d := 8) rfl rfl rfl fun _ h ↦ h).add
      (l.word 536 (.bin .add .W64 (.reg .r15) (.load 0 536 8)) (by decide) rfl
        (ptrv (h.rv (r := .r15) (x := w.p + BitVec.ofNat 64 i) (by simp)) e1))).add
      (l.word 600 (.bin .sub .W64 (.load 0 600 8) (.load 0 536 8)) (by decide) rfl
        (subv (m := s3) (h.load (by simp)) e1 hs))).add
      (l.word 496 (.lit 0) (x := BitVec.ofNat 64 0) (by decide) rfl rfl)).sub
      (ex' := (496, BitVec.ofNat 64 0) :: exB w (w.p + BitVec.ofNat 64 i) s2 s3 O N) (fun q hq ↦ by
        simp only [exB, exR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) fun _ h ↦ h
    exact at619 c hw hT hO back (fun st' ↦ cont st' hax) (Nat.zero_le N) (fun h ↦ h) h1 l.pc

end

end

end ProverAsm.Runtime.Topo.Mount
