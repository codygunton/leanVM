module

public import ProverAsm.Bus.X64.LeafFns.AddCuts
public import ProverAsm.Bus.X64.LeafFns.AddTerms

/-!
# `leaf::add_term`: the search of the term's source

- `AddTo`: the contract; `pm`: a call;
- `Ld`: the ghosts of the `Vec`'s header and of the term; `HeadP`: a loop's head;
- `scan_step`: one element: to the next one, to the append, or to the element found.
-/

namespace ProverAsm.Bus.X64.LeafFns.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil vblk)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt)
open ProverAsm.Model.Bus.Leaves (Term Source addTerm)
open ProverAsm.Bus.X64.Balance.Steps (Moved SrcW tagOf limbW term_loads ofNat_inj)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option linter.unusedSectionVars false

@[expose] public section

/-- The symbol. -/
def addTermLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf8add_term"

/-- **The contract of `add_term`**: the `Vec` of the terms `ts` at RDI, its buffer of `cap` entries at `tp`, the term `t`
at RSI; at the return the `Vec` holds `addTerm ts t`, in the same buffer or in the one that took its place. -/
def AddTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ (ts : Array Term) (t : Term) (tp : BitVec 64) (cap : Nat),
    CTo Stp rt S addTermLabel (fun m ↦ objAt m [(.rdi, 24), (.rsi, 48)]) (fun m ↦ [(reg m .rdi, 24)]) (vblk tp 48 cap)
      (fun _ m ↦ TermsAt m.dmem (reg m .rdi) tp ts ∧ UsizeAt m.dmem (reg m .rdi) cap ∧ TermAt m.dmem (reg m .rsi) t ∧
        ts.size < 2 ^ 51)
      fun m came m' ↦ ∃ tp' cap', came = vblk tp' 48 cap' ∧ TermsAt m'.dmem (reg m .rdi) tp' (addTerm ts t) ∧
        UsizeAt m'.dmem (reg m .rdi) cap'

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv r0 : List Blk) : Pm :=
  ⟨rt, S, 32, σ, m, [(reg m .rdi, 24)], gv, r0⟩

/-- **The header's and the term's ghosts.** -/
structure Ld (n : Nat) (t : Term) (tp : BitVec 64) (cap : Nat) (g : Nat → BitVec 64) : Prop where
  cap : g 30 = BitVec.ofNat 64 cap
  buf : g 40 = tp
  len : g 33 = BitVec.ofNat 64 n
  src : SrcW (g 50) (g 51) (g 52) t.1
  coef : ∀ k < 3, g (53 + k) = BitVec.ofNat 64 (limbW t.2 k)

/-- At a loop's head, at element `i`. -/
def HeadP (ts : Array Term) (t : Term) (tp : BitVec 64) (cap i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Ld ts.size t tp cap g ∧ g 41 = BitVec.ofNat 64 (48 * i) ∧ g 43 = BitVec.ofNat 64 (48 * ts.size) ∧
    g 44 = BitVec.ofNat 64 i ∧ Arr d tp ts

/-- At the append. -/
def EndP (ts : Array Term) (t : Term) (tp : BitVec 64) (cap : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Ld ts.size t tp cap g ∧ Arr d tp ts

/-- At the element found, number `i`. -/
def FoundP (ts : Array Term) (t : Term) (tp : BitVec 64) (cap i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Ld ts.size t tp cap g ∧ g 44 = BitVec.ofNat 64 i ∧ Arr d tp ts

/-- Where one element's round ends. -/
def ScanR [Host] (z : Pm) (k : Nat) (bl : List Blk) (T : Nat) (ts : Array Term) (t : Term) (tp : BitVec 64) (cap i : Nat)
    (hi : i < ts.size) (st1 : MachineState) : Prop :=
  (ts[i].1 ≠ t.1 ∧ ((i + 1 = ts.size ∧ ∃ g', AtO z k 3 [1] c32 (fun _ ↦ bl) (EndP ts t tp cap) g' st1) ∨
      (i + 1 < ts.size ∧ ∃ g', AtO z k 3 [1] (hc T) (fun _ ↦ bl) (HeadP ts t tp cap (i + 1)) g' st1))) ∨
    (ts[i].1 = t.1 ∧ ∃ g', AtO z k 3 [1] c85 (fun _ ↦ bl) (FoundP ts t tp cap i) g' st1)

end

public section

variable [Host] {rt : Runtime} {S k : Nat} {σ : RtState} {m : MachineData} {gv r0 : List Blk}
  {ts : Array Term} {t : Term} {tp : BitVec 64} {cap i : Nat} {g : Nat → BitVec 64} {st st1 : MachineState}

theorem Ld.congr {n : Nat} {g' : Nat → BitVec 64} (h : Ld n t tp cap g)
    (e : ∀ j ∈ [30, 40, 33, 50, 51, 52, 53, 54, 55], g' j = g j) : Ld n t tp cap g' := by
  refine ⟨(e 30 (by decide)).trans h.cap, (e 40 (by decide)).trans h.buf, (e 33 (by decide)).trans h.len, ?_, fun k hk ↦ ?_⟩
  · rw [e 50 (by decide), e 51 (by decide), e 52 (by decide)]
    exact h.src
  · rw [e (53 + k) (by interval_cases k <;> decide)]
    exact h.coef k hk

/-- **An element opens**, its tag `t'` known and its place as the loop computes it. -/
theorem scan_open {T t' : Nat} (hT : T < 3) (ht' : t' < 3) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap)
    (hi : i < ts.size) (htag : tagOf ts[i].1 = t')
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] (hc T) (fun _ ↦ vblk tp 48 cap) (HeadP ts t tp cap i) g st) :
    ∃ g1, (∀ j, j ≠ 42 → g1 j = g j) ∧ ((hk T t').envAt k g1 st.data).base 3 = off tp (48 * i) ∧
      AtO (pm rt S σ m gv r0) k 3 [1] (hk T t') (fun _ ↦ vblk tp 48 cap) (fun _ _ ↦ True) g1 st ∧
        TermAt st.data.dmem (off tp (48 * i)) ts[i] := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, h41, -, -, ha⟩ := H.box _ fun _ _ _ ↦ rfl
  have hk' := ckO
  simp only [eg, Bool.and_eq_true] at hk'
  have hO : edgeOk2 σO (hc T) (hd T) 3 (hc T).S [] = true ∧ edgeCk 32 3 [1] (hc T) (hd T) σO 3 [] = true := by
    interval_cases T
    · exact hk'.1.1
    · exact hk'.1.2
    · exact hk'.2
  have h42 : ((hc T).envAt k g st.data).vars 40 + ((hc T).envAt k g st.data).vars 41 = off tp (48 * i) := by
    show g 40 + g 41 = _
    rw [hL.buf, h41, off]
  have hg42 : gOf σO ((hc T).envAt k g st.data) 42 = off tp (48 * i) := by
    show BinOp.apply .add .W64 (((hc T).envAt k g st.data).vars 40) (((hc T).envAt k g st.data).vars 41) = _
    rw [add_eq, h42]
  have hlt : i < cap := Nat.lt_of_lt_of_le hi R.le
  have hb : blks 3 (hd T) (gOf σO ((hc T).envAt k g st.data)) = [(off tp (48 * i), 48)] := by
    rw [← hg42]
    interval_cases T <;> rfl
  have hB := AtO.edge (B := hd T) (σs := σO) (bl' := fun _ ↦ vblk tp 48 cap) (P' := fun _ _ ↦ True) C hA hA.m
    (hA.pc.trans (by interval_cases T <;> rfl)) hO.1 hO.2 fun σ' H' ↦ by
      rw [hb]
      exact H'.move .rfl (R.opIn1 hlt) fun _ _ ↦ trivial
  have hne : ∀ j, j ≠ 42 → gOf σO ((hc T).envAt k g st.data) j = g j := fun j hj ↦ by
    unfold gOf sv σO
    rw [List.lookup_cons, show (j == 42) = false from by simpa using hj]
    rfl
  generalize gOf σO ((hc T).envAt k g st.data) = g1 at hB hne hg42
  have hr3 : ((hd T).regions g1)[3]? = some (off tp (48 * i), 48) := by
    rw [← hg42]
    interval_cases T <;> rfl
  have hbs : ((hd T).envAt k g1 st.data).base 3 = off tp (48 * i) := Env.base_eq hr3
  have htm := ha i hi
  refine ⟨g1, hne, ?_, ?_, htm⟩
  · exact Env.base_eq (show ((hk T t').regions g1)[3]? = _ from hr3)
  · refine AtO.ali (A := { hd T with words := (hd T).words ++ [⟨3, 0, 8, .lit t'⟩] })
      (hB.learn [⟨3, 0, 8, .lit t'⟩] fun w hw ↦ ?_) alH fun q hq ↦ ?_
    · obtain rfl := List.mem_singleton.mp hw
      refine ⟨rfl, ?_⟩
      show UsizeAt st.data.dmem (off (((hd T).envAt k g1 st.data).base 3) 0) (BitVec.ofNat 64 t').toNat
      rw [hbs, show ∀ a, off a 0 = a from BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h := htm.1
      revert h htag
      generalize ts[i].1 = s
      rcases s with a | ⟨a, b⟩ | _ <;> rintro rfl h
      · exact h.1
      · exact h.1
      · exact h
    · have hv : ∀ q ∈ alH, q.1.eval ((hd T).envAt k g1 st.data) = off tp (48 * i) ∧ q.2 = (3, 0) := by
        simp only [alH, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl)
        · refine ⟨?_, rfl⟩
          show BinOp.apply .add .W64 (g1 40) (g1 41) = _
          rw [add_eq, hne 40 (by decide), hne 41 (by decide), hL.buf, h41, off]
        · refine ⟨?_, rfl⟩
          show BinOp.apply .add .W64 (g1 41) (g1 40) = _
          rw [add_eq, hne 40 (by decide), hne 41 (by decide), hL.buf, h41, off, BitVec.add_comm]
      obtain ⟨e1, e2⟩ := hv q hq
      rw [e2]
      refine Eq.trans e1 ?_
      show _ = ((hd T).envAt k g1 st.data).base 3 + BitVec.ofInt 64 0
      rw [hbs]
      exact (BitVec.add_zero _).symm

/-- The test of the list's end. -/
theorem last_iff {T t' : Nat} {g1 : Nat → BitVec 64} (R : Room ts.size tp cap) (hi : i < ts.size)
    (h41 : g1 41 = BitVec.ofNat 64 (48 * i)) (h43 : g1 43 = BitVec.ofNat 64 (48 * ts.size)) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var 43) (.bin .add .W64 (.lit 48) (.var 41))).eval ((hk T t').envAt k g1 st.data) = b) :
    i + 1 = ts.size ↔ b = true := by
  rw [← cmp_iff h]
  show _ ↔ g1 43 = BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g1 41)
  have h1 := R.top
  have h2 := R.le
  rw [add_eq, h41, h43, ← BitVec.ofNat_add]
  constructor
  · intro e
    rw [← e]
    congr 1
    omega
  · intro e
    have := ofNat_inj (by omega) (by omega) e
    omega

/-- A test of a field. -/
theorem field_iff {env : Env} {o j a b : Nat} (ha : env.load 3 o 8 = BitVec.ofNat 64 a) (hb : env.vars j = BitVec.ofNat 64 b)
    (h1 : a < 2 ^ 64) (h2 : b < 2 ^ 64) ⦃c : Bool⦄
    (h : (SBool.not (.cmp .eq .W64 (.load 3 o 8) (.var j))).eval env = c) : a ≠ b ↔ c = true := by
  have h3 := cmp_iff (neg_eval h)
  have h4 : env.load 3 o 8 = env.vars j ↔ (!c) = true := h3
  rw [ha, hb] at h4
  have h5 : a = b ↔ (!c) = true := ⟨fun e ↦ h4.mp (e ▸ rfl), fun e ↦ ofNat_inj h1 h2 (h4.mpr e)⟩
  rw [Ne, h5]
  cases c <;> simp

section leaves

variable {T t' : Nat} {g1 : Nat → BitVec 64} {Sy : SState} (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap)
  (hi : i < ts.size) (hA : AtO (pm rt S σ m gv r0) k 3 [1] (hc T) (fun _ ↦ vblk tp 48 cap) (HeadP ts t tp cap i) g st)
  (hne : ∀ j, j ≠ 42 → g1 j = g j)
  (hO : AtO (pm rt S σ m gv r0) k 3 [1] (hk T t') (fun _ ↦ vblk tp 48 cap) (fun _ _ ↦ True) g1 st)
  (hm : Match ((hk T t').envAt k g1 st.data) Sy st1.data)

include C R hi hA hne hO hm

/-- No element is left. -/
theorem to_end (hck : eg (hk T t') c32 [] Sy [] = true) (hpc : st1.pc = Host.addrOf (k + 32)) :
    ∃ g', AtO (pm rt S σ m gv r0) k 3 [1] c32 (fun _ ↦ vblk tp 48 cap) (EndP ts t tp cap) g' st1 := by
  rw [eg, Bool.and_eq_true] at hck
  refine ⟨_, AtO.stay (B := c32) C hA hO hm hpc hck.1 hck.2 rfl rfl fun d ⟨h1, _, _, _, h2⟩ ↦ ⟨h1.congr fun j hj ↦ ?_, h2⟩⟩
  refine hne j ?_
  rintro rfl
  revert hj
  decide

/-- The next element. -/
theorem to_next (hT : T < 3) (hck : eg (hk T t') (hc T) σN Sy [] = true) (hpc : st1.pc = Host.addrOf (k + (hc T).i)) :
    ∃ g', AtO (pm rt S σ m gv r0) k 3 [1] (hc T) (fun _ ↦ vblk tp 48 cap) (HeadP ts t tp cap (i + 1)) g' st1 := by
  rw [eg, Bool.and_eq_true] at hck
  refine ⟨_, AtO.stay (B := hc T) C hA hO hm hpc hck.1 hck.2 rfl (by interval_cases T <;> rfl)
    fun d ⟨h1, h41, h43, h44, h2⟩ ↦ ⟨h1.congr fun j hj ↦ ?_, ?_, ?_, ?_, h2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hne _ (by decide)
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g1 41) = _
    rw [add_eq, hne 41 (by decide), h41, ← BitVec.ofNat_add]
    congr 1
    omega
  · exact (hne 43 (by decide)).trans h43
  · show BinOp.apply .add .W64 (g1 44) (BitVec.ofNat 64 1) = _
    rw [add_eq, hne 44 (by decide), h44, ← BitVec.ofNat_add]

/-- The element found. -/
theorem to_hit (hck : eg (hk T t') c85 [] Sy [] = true) (hpc : st1.pc = Host.addrOf (k + 85)) :
    ∃ g', AtO (pm rt S σ m gv r0) k 3 [1] c85 (fun _ ↦ vblk tp 48 cap) (FoundP ts t tp cap i) g' st1 := by
  rw [eg, Bool.and_eq_true] at hck
  refine ⟨_, AtO.stay (B := c85) C hA hO hm hpc hck.1 hck.2 rfl rfl
    fun d ⟨h1, _, _, h44, h2⟩ ↦ ⟨h1.congr fun j hj ↦ ?_, (hne 44 (by decide)).trans h44, h2⟩⟩
  refine hne j ?_
  rintro rfl
  revert hj
  decide

end leaves

/-- **One element.** -/
theorem scan_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (R : Room ts.size tp cap) (hi : i < ts.size)
    (hA : AtO (pm rt S σ m gv r0) k 3 [1] (hc (tagOf t.1)) (fun _ ↦ vblk tp 48 cap) (HeadP ts t tp cap i) g st) :
    Eventually (step1 Host.exe) (ScanR (pm rt S σ m gv r0) k (vblk tp 48 cap) (tagOf t.1) ts t tp cap i hi) st := by
  obtain ⟨-, σ1, H⟩ := hA.p
  obtain ⟨hL, h41, h43, -, -⟩ := H.box _ fun _ _ _ ↦ rfl
  have hN := ckN
  simp only [nx, Bool.and_eq_true] at hN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩, d1, d2⟩, e1, e2⟩, f1, f2⟩, q1, q2⟩, r1, r2⟩, s1⟩, s2⟩, s3⟩ := hN
  have hlt : ∀ s : Source, tagOf s < 3 := fun s ↦ by rcases s with _ | _ | _ <;> simp only [tagOf] <;> decide
  obtain ⟨g1, hne, hbs, hO, htm⟩ := scan_open (hlt _) (hlt _) C R hi rfl hA
  have hl := (term_loads (env := (hk (tagOf t.1) (tagOf ts[i].1)).envAt k g1 st.data) (r := 3) (v := ts[i])
    (by rw [hbs]; exact htm)).1
  have hs := hL.src
  have k41 : g1 41 = _ := (hne 41 (by decide)).trans h41
  have k43 : g1 43 = _ := (hne 43 (by decide)).trans h43
  have k51 : g1 51 = g 51 := hne 51 (by decide)
  have k52 : g1 52 = g 52 := hne 52 (by decide)
  have hle : ¬ i + 1 = ts.size → i + 1 < ts.size := fun h ↦ by omega
  unfold ScanR
  revert hO hl hA hs
  generalize hx : ts[i].1 = s'
  generalize t.1 = s
  intro hA hO hl hs
  rcases s with a | ⟨a, b⟩ | _ <;> rcases s' with a' | ⟨a', b'⟩ | _ <;> dsimp only [tagOf] at hA hO hl ⊢
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w00 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    all_goals have hf := field_iff (j := 51) hl.2.1 (k51.trans hs.2.1) hl.2.2 hs.2.2
    · exact .inl ⟨fun e ↦ (hf hc0.2.1).mpr rfl (by injection e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl,
        to_end C R hi hA hne hO hm a1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (hf hc0.2.1).mpr rfl (by injection e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) a2 hpc⟩⟩
    · have he : a' = a := Classical.byContradiction fun h ↦ nomatch (hf hc0.1).mp h
      exact .inr ⟨by rw [he], to_hit C R hi hA hne hO hm s1 hpc⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w01 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl, to_end C R hi hA hne hO hm b1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) b2 hpc⟩⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w02 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl, to_end C R hi hA hne hO hm c1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) c2 hpc⟩⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w10 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl, to_end C R hi hA hne hO hm d1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) d2 hpc⟩⟩
  · obtain ⟨-, l1, l2, l3, l4⟩ := hl
    obtain ⟨-, u1, u2, u3, u4⟩ := hs
    refine At2.walk hp hO (cuts := cuts) (jt := J) w11 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_,
        fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    all_goals have hf := field_iff (j := 51) l1 (k51.trans u1) l3 u3
    all_goals have hf2 := field_iff (j := 52) l2 (k52.trans u2) l4 u4
    · exact .inl ⟨fun e ↦ (hf hc0.2.1).mpr rfl (by injection e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl,
        to_end C R hi hA hne hO hm e1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (hf hc0.2.1).mpr rfl (by injection e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) e2 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (hf2 hc0.2.1).mpr rfl (by injection e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl,
        to_end C R hi hA hne hO hm e1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (hf2 hc0.2.1).mpr rfl (by injection e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) e2 hpc⟩⟩
    · have he : a' = a := Classical.byContradiction fun h ↦ nomatch (hf hc0.2.1).mp h
      have he2 : b' = b := Classical.byContradiction fun h ↦ nomatch (hf2 hc0.1).mp h
      exact .inr ⟨by rw [he, he2], to_hit C R hi hA hne hO hm s2 hpc⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w12 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 hc0.1).mpr rfl, to_end C R hi hA hne hO hm f1 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 hc0.1).mp e),
        to_next C R hi hA hne hO hm (by decide) f2 hpc⟩⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w20 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 (neg_eval hc0.1)).mp e),
        to_next C R hi hA hne hO hm (by decide) q2 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 (neg_eval hc0.1)).mpr rfl, to_end C R hi hA hne hO hm q1 hpc⟩⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w21 ⟨trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inr ⟨hle fun e ↦ (nomatch (last_iff R hi k41 k43 (neg_eval hc0.1)).mp e),
        to_next C R hi hA hne hO hm (by decide) r2 hpc⟩⟩
    · exact .inl ⟨fun e ↦ (nomatch e), .inl ⟨(last_iff R hi k41 k43 (neg_eval hc0.1)).mpr rfl, to_end C R hi hA hne hO hm r1 hpc⟩⟩
  · refine At2.walk hp hO (cuts := cuts) (jt := J) w22 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, hc0, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact .inr ⟨rfl, to_hit C R hi hA hne hO hm s3 hpc⟩

end

#guard_axioms scan_step

end ProverAsm.Bus.X64.LeafFns.Add
