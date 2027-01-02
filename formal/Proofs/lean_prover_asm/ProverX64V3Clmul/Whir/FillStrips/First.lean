module

public import ProverX64V3Clmul.Whir.FillStrips.State

/-!
# The sparse transform's first pass: the block `data` and its first zeros

- `zero7`: the loop of eight elements, whose bytes do not matter. `toH`: **from the entry to the first window**, or a refused allocation.
- `errNo`: the way to `handle_error`.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq and64 add64 ofNat_inj gOf_none)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut)

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 : BitVec 64 × Nat} {w : Nat}
  {g : Nat → BitVec 64}

/-- The stops. -/
abbrev sites [Host] (k : Nat) : List LibSite :=
  [.c "malloc" (Host.addrOf (k + 26)) VecExit, .c "malloc" (Host.addrOf (k + 302)) VecExit, .c "malloc" (Host.addrOf (k + 342)) VecExit]

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}
  {st : MachineState} {P : (Nat → BitVec 64) → DataMem → Prop}

omit [Host] in
theorem sP : Shape (L (pd b)) [] [] (cP (pd b)) := ⟨rfl, rfl, rfl, rfl⟩

omit [Host] in
theorem sNo {i r : Nat} : Shape (L (pd b)) [] [] (cNo i r (pd b)) := ⟨rfl, rfl, rfl, rfl⟩

/-- **The way to `handle_error`.** -/
theorem errNo {tr : MachineState → (MachineState → Prop) → Prop} {x : Fx} (C : Ctx x (L (pd b)) (Gj A D) code k tr) {q : Nat × Nat} (href : Host.refuses)
    (hq : q ∈ [(2176, 2180), (2180, 2184), (2185, 2189)])
    (hA : At2 k x.m0 (L (pd b)).F (x.Out (L (pd b)).F) noH (cNo q.1 q.2 (pd b)) (PB x (L (pd b)).N (Gj A D) P) g st) : Eventually tr VecExit st := by
  refine C.go sNo hA (by simp) noOwn (kNo b q hq) no_dead (fun e he ↦ ?_) fun e he _ SS st' hm hck hpc ↦ ?_
  · simp only [eNo, List.mem_singleton] at he; subst he; rfl
  · simp only [eNo, List.mem_singleton] at he
    subst he
    exact .done _ (vecExit hm hpc (beq_iff_eq.mp hck) (by decide) href)

/-- **An own region in the block `b1`**: the elements from `8 * e` on. -/
theorem data8 (hs : Sg (Fixs A D) (fillW A D c) m S bs d) (hb : b1 ∈ bs) (h2 : b1.2 = 24576) {u : Nat} (hu : u < 128) (hg : g 57 = b1.1 + BitVec.ofNat 64 (192 * u)) :
    OwnOk (fxOf (Fixs A D) (fillW A D c) m S bs d) [(57, 192)] g := own1 (by
  rw [hg]; exact blkReg hb (hs.blk b1 hb).1 (by decide) (by omega))

/-- **The first zeros of `data`**: what they write does not matter. -/
theorem zero7 (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (h2 : b1.2 = 24576)
    (hA : AT A D c m S k b [b1] d (cA7 (pd b)) (fun g _ ↦ (Arg c g ∧ g 50 = b1.1) ∧ g 57 = b1.1 + BitVec.ofNat 64 (192 * 0) ∧ g 60 = BitVec.ofNat 64 (1016 - 8 * 0)) g st) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (fun st ↦ ∃ g, AT A D c m S k b [b1] d (cH (pd b)) (fun g _ ↦ Win c b1 c.start g) g st) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have hN := (hs.blk b1 (by simp)).1
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [b1] d (cA9 (pd b)) (fun g _ ↦ (Arg c g ∧ g 50 = b1.1) ∧ g 57 = b1.1 + BitVec.ofNat 64 (192 * 127)) g st) ?_
    fun st1 ⟨g1, h1⟩ ↦ ?_
  · refine loop (n := 127) (I := fun u st ↦ ∃ g, AT A D c m S k b [b1] d (cA7 (pd b))
      (fun g _ ↦ (Arg c g ∧ g 50 = b1.1) ∧ g 57 = b1.1 + BitVec.ofNat 64 (192 * u) ∧ g 60 = BitVec.ofNat 64 (1016 - 8 * u)) g st) ?_ 0 (by decide) st ⟨g, hA⟩
    intro u hu st ⟨g, hA⟩
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hA.p.p
    have hm7 : more7.eval ((cA7 (pd b)).envAt k g st.data) = !decide (u + 1 = 127) := by
      show (!(SBool.cmp .eq .W64 (addS (.lit (2 ^ 64 - 8)) (v 60)) (.lit 0)).eval _) = _
      rw [ev_eq]
      congr 1
      refine decide_eq_decide.mpr ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 8)) (g 60) = BitVec.ofNat 64 0 ↔ _
      rw [add64, q4]
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, toNat_ofNat_of (by decide), toNat_ofNat_of (by omega), toNat_ofNat_of (by decide)] at this; omega
      · intro e; rw [show u = 126 by omega]; decide
    have q57 : BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 192) = b1.1 + BitVec.ofNat 64 (192 * (u + 1)) := by
      rw [add64, q3, add_ofNat_add]; rfl
    have b57 : ∀ env : Env, env.base 22 = g 57 → (Sym.ptr 22 192).eval env = b1.1 + BitVec.ofNat 64 (192 * (u + 1)) := fun env e ↦ by
      refine (ChunkWalk.ev_ptr (o := 192)).trans ?_
      rw [e, q3, add_ofNat_add]; rfl
    have hbase : ((cA7 (pd b)).envAt k g st.data).base 22 = g 57 := Env.base_eq (env := (cA7 (pd b)).envAt k g st.data) ((show Shape (L (pd b)) [] [(57, 192)] (cA7 (pd b)) from sCut).own_get (i := 0) rfl g)
    refine C.go sCut hA (by simp) (data8 hs (by simp) h2 (by omega) q3) (kA7 b) no_dead (fun e he ↦ ?_) fun e he hcs SS st' hm hck hpc ↦ ?_
    · simp only [eA7, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
    simp only [eA7, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hlt : ¬ u + 1 = 127 := by simpa using hm7.symm.trans (hcs (more7, true) (by simp [Ed.to]))
      refine .done _ (.inr ⟨by omega, ?_⟩)
      refine C.to hA sCut (data8 hs (by simp) h2 (by omega) q3) sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (lim1 sCut (Nat.le_refl _)) (by simp) (own := [(57, 192)])
        (data8 hs (by simp) h2 (u := u + 1) (by omega) (b57 _ hbase)) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨⟨q1.of fun i hi ↦ ?_, q2⟩, b57 _ hbase, ?_⟩
      · exact ChunkWalk.gOf_low (N := 50) (by rfl) _ hi
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 8)) (g 60) = _
        rw [add64, q4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, toNat_ofNat_of (by decide), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; omega
    · have hlt : u + 1 = 127 := by simpa using hm7.symm.trans (hcs (more7, false) (by simp [Ed.to]))
      refine .done _ (.inl ⟨hlt, ?_⟩)
      refine C.to hA sCut (data8 hs (by simp) h2 (by omega) q3) sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (lim1 sCut (Nat.le_refl _)) (by simp) (own := [(57, 192)])
        (data8 hs (by simp) h2 (u := u + 1) (by omega) (b57 _ hbase)) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨⟨q1.of fun i hi ↦ ?_, q2⟩, ?_⟩
      · exact ChunkWalk.gOf_low (N := 50) (by rfl) _ hi
      · exact (b57 _ hbase).trans (by rw [hlt])
  · obtain ⟨⟨q1, q2⟩, q3⟩ := h1.p.p
    refine C.go sCut h1 (by simp) (data8 hs (by simp) h2 (by omega) q3) (kA9 b) no_dead (fun e he ↦ ?_) fun e he hcs SS st' hm hck hpc ↦ ?_
    · simp only [eA9, List.mem_singleton] at he; subst he; trivial
    simp only [eA9, List.mem_singleton] at he
    subst he
    refine .done _ (C.to h1 sCut (data8 hs (by simp) h2 (by omega) q3) sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (lim1 sCut (Nat.le_refl _)) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨q1.of fun i hi ↦ ChunkWalk.gOf_low (N := 50) (by rfl) _ hi, q2, q1.g4⟩)

/-- **From the entry to the first window**, or a refused allocation. -/
theorem toH (hp : Placed code k) (h : Clm A D c m S) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S) (hstop : ∀ st, ClaimNull (sites k) st → stop st)
    (cont : ∀ st b1 g d, b1.2 = 24576 → Sg (Fixs A D) (fillW A D c) m S [b1] d → AT A D c m S k b [b1] d (cH (pd b)) (fun g _ ↦ Win c b1 c.start g) g st →
      AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End n [b1] st) :
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End (n + 1) [] ⟨m, Host.addrOf k⟩ := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  have hs0 : Sg (Fixs A D) (fillW A D c) m S [] m.dmem := hcl.sg0 fun q hq ↦ by
    have hN := h.inv.place.stage
    obtain ⟨i, hi, rfl⟩ := byteOfRange (by unfold NoWrap; omega) (fillW_stage hq)
    exact h.inv.stage i hi
  have C := hcl.ctx (rt := rt) hs0 hp
  refine Cl.runs (Eventually.bindR (atP hp h hb hs0) fun st1 ⟨g1, h1⟩ ↦ ?_)
  refine C.go sP h1 (by simp) noOwn (kP b) no_dead (fun e he ↦ ?_) fun e he _ SS st2 hm hck hpc ↦ ?_
  · simp only [eP, List.mem_singleton] at he; subst he; rfl
  simp only [eP, List.mem_singleton] at he
  subst he
  simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  refine .done _ (.inr (hcl.malloc (B := cA (pd b)) (j := 50) hs0 hF h1 sP sCut hm hpc hco hrsp (N := 24576) (by rw [show reg st2.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl)
    (by decide) (by decide) (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl fun st3 bs' g3 hs3 h3 hr hnl hg ↦ ?_))
  have ha : Arg c g3 := h1.p.p.of fun i hi ↦ hg i (by omega)
  have C3 := hcl.ctx (rt := rt) hs3 hp
  by_cases h0 : g3 50 = 0
  · refine Cl.runs (Eventually.monoR (hcl.null (Cs := sites k) (by simp [cA, Lay.cut]) h3 (j := 50) (by cases b <;> rfl) h0 (hnl h0) ?_) fun _ h ↦ .inl (hstop _ h))
    have C4 : Ctx (fxOf (Fixs A D) (fillW A D c) m S bs' st3.data.dmem) (L (pd b)) (Gj A D) code k (step1Acc _ _ Host.exe) := ⟨hp, fun _ _ h ↦ h, C3.ok, C3.con⟩
    refine C4.go sCut h3 (by simp) noOwn (kA b) no_dead (fun e he ↦ ?_) fun e he hcs SS st4 hm hck hpc ↦ ?_
    · simp only [eA, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
    simp only [eA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨g4, h4⟩ := edTo (P' := fun _ _ ↦ True) (σ := []) (y := fun _ ↦ true) C4 h3 sCut sNo hm hpc hck rfl rfl fun _ ↦ trivial
      exact errNo C4 (hnl h0) (q := (2176, 2180)) (by simp) h4
    · have := hcs (zeroS (v 50), false) (by simp [Ed.to])
      rw [zero_eval] at this
      exact absurd h0 (of_decide_eq_false this)
  · obtain rfl : bs' = [(g3 50, 24576)] := (hr.resolve_left fun h ↦ h0 h.1).1
    refine Cl.runs (Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [(g3 50, 24576)] st3.data.dmem (cA7 (pd b))
      (fun g _ ↦ (Arg c g ∧ g 50 = g3 50) ∧ g 57 = g3 50 + BitVec.ofNat 64 (192 * 0) ∧ g 60 = BitVec.ofNat 64 (1016 - 8 * 0)) g st) ?_ fun st4 ⟨g4, h4⟩ ↦
        Eventually.monoR (zero7 hp h hs3 rfl h4) fun st5 ⟨g5, h5⟩ ↦ .inr (cont st5 _ g5 _ rfl hs3 h5))
    refine C3.go sCut h3 (by simp) noOwn (kA b) no_dead (fun e he ↦ ?_) fun e he hcs SS st4 hm hck hpc ↦ ?_
    · simp only [eA, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
    simp only [eA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have := hcs (zeroS (v 50), true) (by simp [Ed.to])
      rw [zero_eval] at this
      exact absurd (of_decide_eq_true this) h0
    · have q57 : g3 50 = g3 50 + BitVec.ofNat 64 (192 * 0) := (BitVec.add_zero _).symm
      exact .done _ (C3.to h3 sCut noOwn sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own := [(57, 192)]) (data8 (b1 := (g3 50, 24576)) hs3 (by simp) rfl (u := 0) (by decide) q57)
        (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun _ ↦ ⟨⟨ha.of fun i hi ↦ ChunkWalk.gOf_low (N := 50) (by rfl) _ hi, rfl⟩, q57, rfl⟩)

end

end

end ProverX64V3Clmul.Whir.FillStrips
