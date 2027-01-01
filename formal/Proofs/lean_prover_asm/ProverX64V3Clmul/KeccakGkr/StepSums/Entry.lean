module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Steps1

/-!
# `step_sums`' sums trampoline: its entry

`atEntry`: the claim's entry is at the cut `entry`, its regions the objects of the job's environment (`gE`). `sE`: the prologue, to the first task.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)

@[expose] public section

/-- The entry's ghosts: the machine's (`fixedG`), then the job's words. -/
def gE [Kraken.Labels] (L : Lay) (x : Ctx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG x.m0 (fsz L) j else
    [gotAddr "memset", addrOf permLabel, x.y.pr, x.y.view, x.y.fr, x.y.f, x.y.gv, x.y.fv, x.y.np, 0, 0, 0, x.y.buf, BitVec.ofNat 64 512,
      BitVec.ofNat 64 x.y.n, x.y.cp, BitVec.ofNat 64 x.y.committed.size, x.y.gp, BitVec.ofNat 64 x.y.gs.length, x.y.fp,
      BitVec.ofNat 64 x.y.gs.length].getD (j - 18) 0

/-- At the entry. -/
def PE [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Base x g d ∧ ∀ q, x.Buf q → d.dmem.get? q = x.m0.dmem.get? q

end

public section

variable [Kraken.Labels] {L : Lay} {x : Ctx}

theorem gE_fixed (L : Lay) (x : Ctx) : Fixed x.m0 (fsz L) (gE L x) := by
  have e : ∀ j < 18, gE L x j = fixedG x.m0 (fsz L) j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem gE_base (h : Ok L x) : Base x (gE L x) x.m0 where
  df := h.df.df
  g18 := rfl
  g19 := rfl
  g20 := rfl
  g21 := rfl
  g22 := rfl
  g23 := rfl
  g24 := rfl
  g25 := rfl
  g26 := rfl
  g30 := rfl
  g31 := rfl
  g32 := rfl
  g33 := rfl
  g34 := rfl
  g35 := rfl
  g36 := rfl
  g37 := rfl
  g38 := rfl
  fr := SameOutside.refl _ _

omit [Kraken.Labels] in
/-- The bytes of a word of memory, as a cut has them. -/
theorem word_bytes {d : DataMem} {a b : BitVec 64} {off n : Nat} {v : BitVec 64} (h : WordAt d a 8 n) (ha : b + BitVec.ofNat 64 off = a)
    (hv : v.toNat = n) : ∀ i < 8, d.get? (b + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf v i) := fun i hi ↦ by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ha, h.byte hi, Sym.byteOf, hv, Nat.pow_mul]

omit [Kraken.Labels] in
/-- The permutation table's bytes. -/
theorem perm_bytes : ∀ q < 64, ∀ i < 8, UInt8.ofNat (permValue / 256 ^ (8 * q + i)) =
    Sym.byteOf (BitVec.ofNat 64 (ProverAsm.Model.KeccakGkr.stepOf q)) i := by decide +kernel

/-- Every word that the cuts know is in memory at the entry. -/
theorem entry_words (h : Ok L x) {env : Env} (hb : ∀ r < 11, env.base r = [gE L x 17, x.y.e, x.y.pr, x.y.view, x.y.fr, x.y.f, x.y.gv, x.y.fv, x.y.np,
    gotAddr "memset", addrOf permLabel].getD r 0) (hv : ∀ j < 39, env.vars j = gE L x j) :
    ∀ w ∈ readWords, ∀ i < w.n, x.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have hE := h.env
  have nT : (BitVec.ofNat 64 512).toNat = x.y.w := (x.y.w_eq hE.nLog9 hE.n_pos).symm
  have n1 := toNat_ofNat_of (LibcWitness.WordAt.lt64 hE.np)
  have n2 := toNat_ofNat_of (LibcWitness.WordAt.lt64 hE.gv.2)
  have n3 := toNat_ofNat_of (LibcWitness.WordAt.lt64 hE.f.2.2.2.1)
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have p : ∀ {r : Nat} {a : BitVec 64}, env.base r = a → (Sym.eval env (.ptr r 0)).toNat = a.toNat := fun {r a} e ↦ by
    show (env.base r + BitVec.ofInt 64 0).toNat = _
    rw [e]; exact congrArg _ (BitVec.add_zero a)
  have b := fun r (hr : r < 11) ↦ hb r hr
  have v := fun j (hj : j < 39) ↦ hv j hj
  intro w hw
  simp only [readWords, chainWords, labWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | hw
  · exact word_bytes hE.e ((congrArg (· + _) (b 1 (by decide))).trans (z _)) (p (b 2 (by decide)))
  · exact word_bytes hE.pr.1 ((congrArg (· + _) (b 2 (by decide))).trans (z _)) (p (b 4 (by decide)))
  · exact word_bytes hE.pr.2 (congrArg (· + _) (b 2 (by decide))) (p (b 3 (by decide)))
  · exact word_bytes hE.view.1 ((congrArg (· + _) (b 3 (by decide))).trans (z _)) (congrArg BitVec.toNat (v 30 (by decide)))
  · exact word_bytes hE.view.2.1 (congrArg (· + _) (b 3 (by decide))) ((congrArg BitVec.toNat (v 31 (by decide))).trans nT)
  · exact word_bytes hE.view.2.2 (congrArg (· + _) (b 3 (by decide))) ((congrArg BitVec.toNat (v 32 (by decide))).trans n1)
  · exact word_bytes hE.fr ((congrArg (· + _) (b 4 (by decide))).trans (z _)) (p (b 5 (by decide)))
  · exact word_bytes hE.f.1 ((congrArg (· + _) (b 5 (by decide))).trans (z _)) (p (b 6 (by decide)))
  · exact word_bytes hE.f.2.1 (congrArg (· + _) (b 5 (by decide))) (p (b 7 (by decide)))
  · exact word_bytes hE.f.2.2.1 (congrArg (· + _) (b 5 (by decide))) (congrArg BitVec.toNat (v 33 (by decide)))
  · exact word_bytes hE.f.2.2.2.1 (congrArg (· + _) (b 5 (by decide))) ((congrArg BitVec.toNat (v 34 (by decide))).trans n3)
  · exact word_bytes hE.f.2.2.2.2 (congrArg (· + _) (b 5 (by decide))) (p (b 8 (by decide)))
  · exact word_bytes hE.gv.1 (congrArg (· + _) (b 6 (by decide))) (congrArg BitVec.toNat (v 35 (by decide)))
  · exact word_bytes hE.gv.2 (congrArg (· + _) (b 6 (by decide))) ((congrArg BitVec.toNat (v 36 (by decide))).trans n2)
  · exact word_bytes hE.fv.1 (congrArg (· + _) (b 7 (by decide))) (congrArg BitVec.toNat (v 37 (by decide)))
  · exact word_bytes hE.fv.2 (congrArg (· + _) (b 7 (by decide))) ((congrArg BitVec.toNat (v 38 (by decide))).trans n2)
  · exact word_bytes hE.np ((congrArg (· + _) (b 8 (by decide))).trans (z _)) ((congrArg BitVec.toNat (v 32 (by decide))).trans n1)
  · exact word_bytes h.got ((congrArg (· + _) (b 9 (by decide))).trans (z _)) rfl
  · simp only [permWords, List.mem_map, List.mem_range] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    intro i hi
    have hi : i < 8 := hi
    show x.m0.dmem.get? (env.base 10 + BitVec.ofNat 64 (8 * q + i)) = some (Sym.byteOf (BitVec.ofNat 64 _) i)
    rw [b 10 (by decide), ← perm_bytes q hq i hi]
    exact hE.perm.1.byte (i := 8 * q + i) (by omega)

/-- The regions of the entry are well formed. -/
theorem entry_wf (h : Ok L x) {A : Cut2} (hrs : A.rs = rsB L) (hro : A.ro = roB) (ret : BitVec 64) : (A.env (gE L x) x.m0 ret).WFRo := by
  have hf := gE_fixed L x
  have hB := gE_base h
  have hrs' : A.rs = rsB L ++ [] := by rw [hrs, List.append_nil]
  have hfb := h.fb hf; have hrsp := h.rsp; have hroom := h.room
  have none11 : ∀ {r j n : Nat}, ([] : List (Nat × Nat))[r]? = some (j, n) → False := fun hn ↦ by simp at hn
  refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hn hne hr hr' ↦ ?_⟩
  · rcases h.regions hf hB hrs' hr with ⟨rfl, rfl, rfl⟩ | ⟨-, -, hw, -⟩ | ⟨-, j, hj, -⟩
    · omega
    · exact hw
    · exact (none11 hj).elim
  · rcases h.regions hf hB hrs' hr with ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, -, hR⟩ | ⟨-, j, hj, -⟩
    · have hs := (h.scrR _).1 (h.frameB hf hi).1
      obtain ⟨o, ho, e⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S) (n := x.S + 8) (a := gE L x 17 + BitVec.ofNat 64 i)
        (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; exact hs.1) (by rw [KeccakGkr.toNat_sub_of_le hrsp.1]; omega)
      show (x.m0.dmem.get? _).isSome
      rw [e]
      exact h.stk.2.2 o ho
    · exact h.rdM _ (hR i hi)
    · exact (none11 hj).elim
  · rcases h.regions hf hB hrs' hr with ⟨rfl, rfl, rfl⟩ | ⟨h0, h1, -⟩ | ⟨-, j, hj, -⟩
    · rcases h.regions hf hB hrs' hr' with ⟨rfl, -⟩ | ⟨-, -, -, hn', hR⟩ | ⟨-, j, hj, -⟩
      · exact absurd rfl hne
      · exact apart_of (by omega) hn' fun i hi i' hi' e ↦ (h.off _ (h.frameB hf hi).1).1 (e ▸ hR i' hi')
      · exact (none11 hj).elim
    · refine absurd ?_ hn
      show r ∈ A.ro
      rw [hro]; interval_cases r <;> decide
    · exact (none11 hj).elim

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **The claim's entry** is at the cut `entry`. -/
theorem atEntry (h : Ok L x) : At2 k x.m0 (fsz L) (x.Out L) noH (entry L) (PE x) (gE L x) ⟨x.m0, Host.addrOf k⟩ := by
  have hf := gE_fixed L x
  have hB := gE_base h
  have hrsp := h.rsp; have hfb := h.fb hf
  refine ⟨rfl, hf, entry_wf h rfl rfl _, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp), Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi ho ↦ ?_, (fun r hr ↦ by cases hr),
      hB, fun _ _ ↦ rfl⟩
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf x.m0 = gE L x 17 + BitVec.ofInt 64 ((fsz L : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · have hw' : w = ⟨0, fsz L, 8, .var 16⟩ ∨ w ∈ readWords := List.mem_cons.mp hw
    rcases hw' with rfl | hw'
    · show x.m0.dmem.get? (gE L x 17 + BitVec.ofNat 64 (fsz L + i)) = some (Sym.byteOf (gE L x 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := h.stk.2.2 (x.S + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · refine entry_words h (env := (entry L).envAt k (gE L x) x.m0) (fun r hr ↦ ?_) (fun j _ ↦ rfl) w hw' i hi
      have g5 : gE L x 5 = x.y.e := (hf.regs .rdi).trans h.rdi
      interval_cases r <;> first | rfl | exact g5
  · have hp' : p ∈ [(msGot, 9), (permLabel, 10)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl
  · rcases h.regions hf hB (A := entry L) (ex := []) rfl hr with ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, -, hR⟩ | ⟨-, j, hj, -⟩
    · rcases ho with ho | ho
      · exact (h.off _ (h.frameB hf hi).1).2 ho
      · have := (h.frameB hf hi).2; omega
    · rcases ho with ho | ⟨h1, h2⟩
      · exact h.sep _ ho (hR i hi)
      · exact (h.off _ ((h.scrR _).2 ⟨h1, by omega⟩)).1 (hR i hi)
    · simp at hj

variable {code : List Directive} (C : TrampCode L code)

include C

/-- **The prologue**, to the claim's first task. -/
theorem sE (hp : Placed code k) (h : Ok L x) (hl : Lift tr x.Rd x.Wr) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH (c21 L) (P21 x x.c.start) g' st') ⟨x.m0, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hB := hA.p.1
  have h4 : (gE L x 4).toNat = x.c.start := (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans h.rsi
  have h3 : (gE L x 3).toNat = x.c.stop := (congrArg BitVec.toNat (hA.fixed.regs .rdx)).trans h.rdx
  refine At2.walkR hl hp hA (h.cutIn0 hA.fixed hB rfl rfl) C.wE ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩
    have e := ev_ult ((entry L).envAt k (gE L x) x.m0) (.var 4) (.var 3)
    have hc' : (!decide ((gE L x 4).toNat < (gE L x 3).toNat)) = true := (congrArg (!·) e).symm.trans hc.1
    have : ¬ (gE L x 4).toNat < (gE L x 3).toNat := by simpa using hc'
    have := h.st
    omega
  · rintro st1 ⟨hm, -, hpc⟩
    obtain ⟨hB', hb⟩ := leafF h (g' := gOf σE ((entry L).envAt k (gE L x) x.m0)) hA hB (ex := []) (List.append_nil _).symm hm (frame_le L).2
      (edge_lim C.ok_wE.1) fun j h1 h2 ↦ by interval_cases j <;> rfl
    refine .done _ ⟨_, edge (B := c21 L) hA hm hpc C.ok_wE (fun _ h ↦ .inl h) (fresh2_none (Nat.le_refl _)) (by rintro q ⟨⟩) rfl
      ⟨{ hB' with t1 := Nat.le_refl _, t2 := h.st, g50 := ?_ }, buffer_congr hb (x.y.bufAt_start h.bufM _)⟩⟩
    show gE L x 4 = _
    rw [← h4, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverX64V3Clmul.KeccakGkr.StepSums
