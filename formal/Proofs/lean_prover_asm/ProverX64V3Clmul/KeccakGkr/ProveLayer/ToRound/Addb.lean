module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.ObjWalk
import ProverAsm.Heavy

/-!
# A walk over `vpaddb` (x86-64)

The symbolic executor has no rule for `vpaddb`. `runA` runs straight code with it: the executor up to each `vpaddb`, and there `addbS`, whose byte sums are terms; `runA_ok`. `walkA`: such a walk of the run, which writes its frame alone.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows (Goes)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

@[expose] public section

/-- Byte `p` of a sum of bytes, zero-extended. -/
def addByte (a b : List Sym) (p : Nat) : Sym := mkBin .add .W8 (laneByte a p) (laneByte b p)

/-- The lanes of `VPADDB` of 256 bits. -/
def addB (a b : List Sym) : List Sym := mkLanes 4 (assembleLane (addByte a b))

/-- **One `vpaddb`.** -/
def addbS (d : Directive) (S : SState) : Option SState := match d with
  | .instr (.avx .W64 .W256 (.vpadd .W8 dst src1 src2)) => (VStep.vex2 (fun a b ↦ some (addB a b)) dst src1 src2 S).map (·.1)
  | _ => none

/-- **Straight code with `vpaddb` at the places `adds`.** -/
def runA (code : List Directive) (jt : List (Nat × Nat)) (cuts adds : List Nat) : Nat → Nat → SState → Option (List Leaf)
  | 0, _, _ => none
  | n + 1, i, S => match run code jt (cuts ++ adds) i S with
    | some [⟨[], S', .at j⟩] => if adds.contains j then (match (code[j]?).bind (addbS · S') with
        | some S'' => runA code jt cuts adds n (j + 1) S''
        | none => none) else some [⟨[], S', .at j⟩]
    | r => r

/-- The stops of such a walk: a place, or a call, by a label or by a value, that returns to `j`. -/
def okV (j : Nat) : Stop → Bool
  | .at _ => true
  | .call _ i => decide (i = j)
  | .callAt _ i => decide (i = j)
  | _ => false

/-- A walk's check by `runA`. -/
def ranA (code : List Directive) (jt : List (Nat × Nat)) (cuts adds : List Nat) (n i : Nat) (S : SState) (ok : Leaf → Bool) : Bool := match runA code jt cuts adds n i S with
  | some lv => lv.all ok
  | none => false

end

public section

theorem ranA_get {code : List Directive} {jt : List (Nat × Nat)} {cuts adds : List Nat} {n i : Nat} {S : SState} {ok : Leaf → Bool} (h : ranA code jt cuts adds n i S ok = true) :
    ∃ lv, runA code jt cuts adds n i S = some lv ∧ lv.all ok = true := by
  unfold ranA at h
  split at h
  · rename_i lv e; exact ⟨lv, e, h⟩
  · cases h

section
variable [Kraken.Labels] {env : Env}

theorem vecOk_addB {la lb : List Sym} {a b : BitVec AvxWidth.W256.bits} (ha : VecOk env la a) (hb : VecOk env lb b) (h : Width.W8.toLaneWidth.bits < AvxWidth.W256.bits) :
    VecOk env (addB la lb) (BitVec.packedBinOp Width.W8.toLaneWidth (· + ·) a b h) := vecOk_assemble (w := .W256) fun p hp ↦ by
  rw [show (BitVec.packedBinOp Width.W8.toLaneWidth (· + ·) a b h).lane 8 p = _ from lane_packedBinOp (simdW := .W256) .W8 _ a b h p (by show p < 256 / 8; have : 8 * p + 8 ≤ 256 := hp; omega),
    addByte, eval_mkBin]
  show BinOp.apply .add .W8 ((laneByte la p).eval env) ((laneByte lb p).eval env) = _
  rw [eval_laneByte ha hp, eval_laneByte hb hp]
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  simp

end

variable [Host] {env : Env}

/-- **`addbS` is sound.** -/
theorem addbS_ok {d : Directive} {k : Nat} (hdp : [d].IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (h : addbS d S = some S') :
    Eventually (step1 Host.exe) (fun st ↦ Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) ⟨m, Host.addrOf k⟩ := by
  unfold addbS at h
  split at h
  · rename_i dst src1 src2
    obtain ⟨⟨S1, e⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have hf : e = .fall := by
      simp only [VStep.vex2, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := h1
      cases h1
      rfl
    subst hf
    refine Eventually.step1 (Host.eventually_of_interpE (env := env) hdp ?_)
    have h8 : Width.W8.toLaneWidth.bits < AvxWidth.W256.bits := by decide
    have hv := vex2_ok (w := .W256) (fun a b ↦ BitVec.packedBinOp Width.W8.toLaneWidth (· + ·) a b h8) (F := fun a b ↦ some (addB a b)) (fun la lb r a b hr ha hb ↦ by
      obtain rfl := Option.some.inj hr
      exact vecOk_addB ha hb h8) hwf hm h1 ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
    simp only [Directive.interp, Instr.interp, AvxOperation.interp]
    exact hv
  · cases h

theorem runA_ok {code : List Directive} {jt : List (Nat × Nat)} {cuts adds : List Nat} {k : Nat} (hp : Placed code k) (hwf : env.WFRo) : ∀ (n i : Nat) (S : SState) (lv : List Leaf), runA code jt cuts adds n i S = some lv →
    (∀ lf ∈ lv, lf.stop.RetOk env k) → ∀ m, Match env S m → Eventually (step1 Host.exe) (fun st ↦ ∃ lf ∈ lv, lf.Holds env k st) ⟨m, Host.addrOf (k + i)⟩
  | 0, _, _, _, h, _, _, _ => by cases h
  | n + 1, i, S, lv, h, hret, m, hm => by
    unfold runA at h
    split at h
    · rename_i S' j hr
      split at h
      · split at h
        · rename_i S'' hs
          obtain ⟨d, hd, hs⟩ := Option.bind_eq_some_iff.mp hs
          refine (run_reaches hp hr hwf (fun lf hlf ↦ by rw [List.mem_singleton.mp hlf]; trivial) hm).bind fun st ⟨lf, hlf, h1, _, h3⟩ ↦ ?_
          rw [List.mem_singleton.mp hlf] at h1 h3
          obtain ⟨d1, pc⟩ := st
          obtain rfl : pc = Host.addrOf (k + j) := h3
          refine (addbS_ok (placed_infix hp hd) hwf h1 hs).bind fun st ⟨h4, h5⟩ ↦ ?_
          obtain ⟨d2, pc⟩ := st
          obtain rfl : pc = Host.addrOf (k + j + 1) := h5
          exact runA_ok hp hwf n (j + 1) S'' lv h hret d2 h4
        · cases h
      · cases h
        exact run_reaches hp hr hwf hret hm
    · exact run_reaches hp h hwf hret hm

variable {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 : MachineState} {M : MachineState → Prop}

/-- **A walk with `vpaddb`** that writes its frame alone. -/
theorem walkA (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry c) {i : Nat} {st : MachineState} (h : AtL k c lines bl sp pf pv σ i st) (j : Nat) {cuts adds : List Nat} {n : Nat} {fx : List Fx} {kn : List (Reg64 × Sym)}
    {vr : List RegMm} {vs : List (RegMm × List Sym)} {wds : List Write} {bd : List (Sym × Nat)} {Ts : List To}
    (hw : ∃ lv, runA ProverProveLayer.code jumpTargets cuts adds n i (sS fx [] [] kn [] vr vs wds bd) = some lv ∧ lv.all (fun lf ↦ Ts.any (·.ok lf)) = true) (hT : (fx.all Fx.okB && Ts.all fun T ↦ T.hp.isEmpty && okV j T.stop) = true)
    (hk : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (oE st.data c fx [] [] (k + j))) kn) (hv : AllOf (fun p ↦ VecOk (oE st.data c fx [] [] (k + j)) p.2 (st.data.zmms.get512 p.1)) vs)
    (hwd : AllOf (fun w' : Write ↦ ∀ i < w'.n, st.data.dmem.get? ((oE st.data c fx [] [] (k + j)).base w'.r + BitVec.ofNat 64 (w'.off + i)) = some (NativeRustcX64.Sym.byteOf (w'.v.eval (oE st.data c fx [] [] (k + j))) i)) wds)
    (hb : AllOf (fun p ↦ (p.1.eval (oE st.data c fx [] [] (k + j))).toNat < p.2) bd)
    (cont : ∀ T ∈ Ts, ∀ st', Went k c lines bl sp pf pv σ (oE st.data c fx [] [] (k + j)) T st st' → Base c lines bl sp pf pv σ T.rsp st'.data →
      (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K ((0, 16) :: T.fr) st.data.dmem st'.data.dmem) → Goes k s0 M st') : Goes k s0 M st := fun hr ↦ by
  rw [Bool.and_eq_true] at hT
  obtain ⟨hfx, hT⟩ := hT
  have hT' := List.all_eq_true.mp hT
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hT'
  have hH : ∀ T ∈ Ts, ∀ q, ¬T.Heap (oE st.data c fx [] [] (k + j)) q := fun T h q ⟨_, hx, _⟩ ↦ by
    rw [(hT' T h).1] at hx
    cases hx
  have hwf := sE_wf (w := []) (r := []) (ret := (Host.addrOf (k + j)).toBitVec) he h.toBase hfx (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil (fun _ h ↦ absurd h List.not_mem_nil)
  have hm := sE_match (w := []) (r := []) (sw := []) (sr := []) (ret := (Host.addrOf (k + j)).toBitVec) he h.toBase hfx trivial ⟨rfl, rfl⟩ hk (al := []) trivial vr hv hwd hb
  obtain ⟨lv, h1, h2⟩ := hw
  have hl : ∀ lf ∈ lv, ∃ T ∈ Ts, T.ok lf = true := fun lf hlf ↦ List.any_eq_true.mp (List.all_eq_true.mp h2 lf hlf)
  have hev : Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds (oE st.data c fx [] [] (k + j)) k st') st := by
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + i) := h.pc
    refine runA_ok hp hwf n i _ lv h1 (fun lf hlf ↦ ?_) d hm
    obtain ⟨T, hT1, ho⟩ := hl lf hlf
    have h3 := (hT' T hT1).2
    simp only [To.ok, Bool.and_eq_true, decide_eq_true_eq] at ho
    rw [ho.1.1.1.1.1.1.1.1.1]
    cases e : T.stop with
    | «at» _ => trivial
    | call l i' =>
      rw [e] at h3
      rw [show i' = j from of_decide_eq_true h3]
      rfl
    | callAt l i' =>
      rw [e] at h3
      rw [show i' = j from of_decide_eq_true h3]
      rfl
    | _ => rw [e] at h3; cases h3
  refine h.run.goH he h.rsp h.df rfl rfl rfl hwf (dead := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun lf hlf ↦ .inr (hl lf hlf)) hev (fun T h q hq ↦ absurd hq (hH T h q)) fun T h' st' W ↦ ?_
  exact cont T h' st' W (W.base he h.toBase fun q hq ↦ absurd hq (hH T h' q))
    (fun K hK ↦ walk_eff (w := []) he h.run (W.lst.sub fun q hq ↦ ⟨hq.1, id, hH T h' q⟩) hK fun _ h ↦ absurd h List.not_mem_nil) (hr.trans W.reach)

/-- **A callee's entry, called by its address in a register.** -/
theorem Went.callV {i j : Nat} {st st' : MachineState} {env : Env} {T : To} {l : Label} (he : LEntry c) (h : AtL k c lines bl sp pf pv σ i st) (hp : T.hp = []) (W : Went k c lines bl sp pf pv σ env T st st') (hs : T.stop = .callAt (.label l) j)
    (hr : T.rsp = 8) (hrb : env.regs .rbp = reg st.data .rbp := by rfl) : AtCall k c lines bl sp pf pv σ l j st' := by
  have b := W.base he h.toBase (fun q hq ↦ by obtain ⟨_, h, _⟩ := hq; rw [hp] at h; cases h) hrb
  have h' := W.stop
  rw [hr] at b
  rw [hs] at h'
  obtain ⟨p1, p2⟩ := h'
  exact ⟨b, p1, p2⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.walkA
