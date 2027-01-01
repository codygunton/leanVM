module

public import ProverX64V3Clmul.Ntt.Rebuild.Rows
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: a coset

- `layers_val`: **`run_layers` on the stage gives the rows of the job**.
- `enter_layers`, `layers_call`: from a coset (173) to `run_layers`, and to its return (190).
- `rows_start`: from there to the coset's first row (226).
- `coset_run`: a coset, to its end (168). `cosets_run`: the loop over the cosets, to the end of the 8 lanes (140).
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.GatheredRun (lanesOf layersWide lanes_ofFn layers_lane runLayersTables_pos nttEvals_pos)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLivePre RunLayersLivePost LiveRd)

set_option Elab.async false

@[expose] public section

/-- The stage's words. -/
def stageL (x : RbArgs) (t o : Nat) : List K :=
  List.ofFn (n := x.rows * 64) fun i => stageFill (rebuildGp x.p) x.msg x.nLanes t o (i.val / 64) (i.val % 64)

/-- **The call of `run_layers` for coset `i`**: the buffer is after the stage, with the words `xs`. -/
def layArgs (x : RbArgs) (p : BitVec 64) (xs : List K) (t o i : Nat) : RunLayersArgs :=
  ⟨x.p.deepStart, x.scr p, xs, some (p, stageL x t o), 64, x.p.start, x.p.start, x.coset i, some (x.lp i, x.live i)⟩

/-- **At coset `i`** (173). -/
structure CosAt [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t o i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 173)
  rbx : reg st.data .rbx = x.recAt i
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (octL x m0 (cellOf D c) line.1 t o) t o (x.start i) 0 st.data
  staged : Staged x line.1 t o st.data.dmem

/-- **At `run_layers`' entry**, from the memory `d`. -/
structure Laid [Host] (k : Nat) (x : RbArgs) (m0 : MachineData) (p : BitVec 64) (i : Nat) (ws : List (Nat × BitVec 64))
    (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = Kraken.label! runLayersLabel
  ret : retOf s.data = Host.addrOf (k + 190)
  rsp : rspOf s.data = lowB m0
  df : s.data.df = false
  kept : Kept d s.data.dmem
  same : SameOutside d s.data.dmem (InRange (lowB m0) 376)
  frame : Frame ws m0 s.data.dmem
  rbx : reg s.data .rbx = x.recAt i
  rdi : reg s.data .rdi = x.ntt
  rsi : reg s.data .rsi = x.scr p
  rdx : reg s.data .rdx = BitVec.ofNat 64 (x.rows * 64)
  rcx : reg s.data .rcx = p
  r8 : reg s.data .r8 = BitVec.ofNat 64 (x.rows * 64)
  r9 : reg s.data .r9 = BitVec.ofNat 64 x.p.deepStart
  a1 : stackArg s.data 1 = 64
  a2 : stackArg s.data 2 = x.p.start
  a3 : stackArg s.data 3 = x.p.start
  a4 : stackArg s.data 4 = x.coset i
  a5 : stackArg s.data 5 = (x.lp i).toNat
  a6 : stackArg s.data 6 = (x.live i).length

/-- **At `run_layers`' return** (190), from the memory `d`: the live rows are in the scratch. -/
structure Back [Host] (D : Disp) (x : RbArgs) (k : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost) (p : BitVec 64)
    (t o i : Nat) (ws : List (Nat × BitVec 64)) (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 190)
  rsp : rspOf s.data = lowB m0 + 8#64
  df : s.data.df = false
  rbx : reg s.data .rbx = x.recAt i
  kept : Kept d s.data.dmem
  same : SameOutside d s.data.dmem fun q => scratchRet m0 D.S q ∨ InRange (x.scr p) (8 * (x.rows * 64)) q
  off : ∀ q, InRange (x.scr p) (8 * (x.rows * 64)) q → InWords (γ.tok c.worker) q
  frame : Frame ws m0 s.data.dmem
  baked : Baked x p t o i s.data.dmem

end

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {t o i j e ℓ : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {ws : List (Nat × BitVec 64)} {d0 : DataMem} {len : Nat} {pos : Nat}
  {p : BitVec 64}

omit [Host] in
/-- **`run_layers` on the stage gives the job's rows.** -/
theorem layers_val (hS : x.Shape) (ho : o < x.n / 8) (ht : t < 2 ^ x.ls / 8) (hi : i < x.cnt) (xs : List K)
    (hj : j < (x.live i).length) {s l : Nat} (hs : s < 8) (hl : l < 8) :
    layersWide x.p.logD (layArgs x p xs t o i) ((x.live i)[j]) (8 * s + l) =
      x.val (x.outRow t i j s) (8 * o + l) := by
  have T := hS.coset i hi
  have hst := hS.start
  have hdp := hS.deep
  have hrow := T.row _ (List.getElem_mem hj)
  have hd8 := hS.sub_dvd
  have hB := hS.rows_eq
  have hlg : (rebuildGp x.p).layer + (rebuildGp x.p).g = x.p.deepStart := Nat.add_sub_cancel' hst
  have hstep : (rebuildGp x.p).step = 2 ^ x.ls := by
    show 2 ^ (x.p.logD - x.p.start - (x.p.deepStart - x.p.start)) = 2 ^ (x.p.logD - x.p.deepStart)
    congr 1
    omega
  -- the replicas of the message, 0 past the lanes
  let G : Buf := fun q l => laneWord x.msg x.nLanes (2 ^ (x.p.logD - x.p.start)) x.n (q % 2 ^ (x.p.logD - x.p.start)) l
  let G' : Buf := fun q l => if l < x.n then G q l else 0
  let σ : Nat → Nat := fun j => if j < 64 then 8 * o + j % 8 else x.n
  have hr8 : ∀ j, 8 * t + j / 8 % 8 < (rebuildGp x.p).step := fun j => by
    rw [hstep]
    omega
  have hlane : ∀ {j}, j < 64 → 8 * o + j % 8 < x.n := fun {j} _ => by
    omega
  have e := Gathered.runGroup_eq (rebuildGp x.p) (by rw [hlg]; exact hdp) (lanesOf 64 xs)
    (some (lanesOf 64 (stageL x t o))) (x.coset i) (fun j => 8 * t + j / 8 % 8) σ hr8 G' (fun r hr j => by
      have hg := (rebuildGp x.p).group_row (by rw [hlg]; exact hdp) (x.coset i) _ r (hr8 j) hr
      show lanesOf 64 (stageL x t o) r j = if σ j < x.n then G _ (σ j) else 0
      by_cases h : j < 64
      · have es : σ j = 8 * o + j % 8 := ite_eq_left h
        rw [es, ite_eq_left (hlane h)]
        refine (lanes_ofFn (R := x.rows) (n := 64) (fun r l => stageFill (rebuildGp x.p) x.msg x.nLanes t o r l) hr
            h).trans
          ?_
        show laneWord x.msg x.nLanes (rebuildGp x.p).B x.n _ _ = laneWord x.msg x.nLanes (rebuildGp x.p).B x.n
          ((x.coset i * (rebuildGp x.p).B + (8 * t + j / 8 % 8) + r * (rebuildGp x.p).step) % (rebuildGp x.p).B) _
        rw [hg.2.2.1]
      · have es : σ j = x.n := ite_eq_right h
        rw [es, ite_eq_right (Nat.lt_irrefl _)]
        exact ite_eq_right h) ((x.live i)[j]) hrow (8 * s + l)
  have e1 : layersWide x.p.logD (layArgs x p xs t o i) ((x.live i)[j]) (8 * s + l) =
      (rebuildGp x.p).runGroup (AdditiveNtt.standard (rebuildGp x.p).D) (lanesOf 64 xs)
        (some (lanesOf 64 (stageL x t o))) (x.coset i) ((x.live i)[j]) (8 * s + l) := by
    unfold Gathered.runGroup
    rw [hlg]
    rfl
  rw [e1, e]
  have es : σ (8 * s + l) = 8 * o + l := by
    have h : σ (8 * s + l) = 8 * o + (8 * s + l) % 8 := ite_eq_left (by omega)
    rw [h]
    omega
  rw [es, layers_lane _ _ _ _ G' G (fun p => ite_eq_left (by omega))]
  -- the row
  have hd := div_mod_of_lt (a := x.start i + j) (show 8 * t + s < 2 ^ x.ls by omega)
  have hsub : x.subs.getD (x.start i + j) 0 = x.coset i * x.rows + (x.live i)[j] := by
    rw [List.getD_eq_getElem?_getD, T.sub j hj, Option.getD_some]
  show _ = rebuildG x.p x.msg x.nLanes (x.subs.getD (x.outRow t i j s / 2 ^ x.ls) 0 * 2 ^ x.ls +
    x.outRow t i j s % 2 ^ x.ls) (8 * o + l)
  rw [show x.outRow t i j s / 2 ^ x.ls = x.start i + j from hd.1, show x.outRow t i j s % 2 ^ x.ls =
      8 * t + s from hd.2,
    hsub]
  show layers _ _ _ _ G (x.coset i * (rebuildGp x.p).B + (8 * t + (8 * s + l) / 8 % 8) +
    (x.live i)[j] * (rebuildGp x.p).step) (8 * o + l) = layers _ _ _ _ G _ _
  congr 1
  rw [hstep, show (rebuildGp x.p).B = x.rows * 2 ^ x.ls from hB.symm, show (8 * s + l) / 8 % 8 = s by omega]
  ring

/-! ## The call -/

theorem rec_rs (hi : i < x.cnt) : (x.recAt i, 48) ∈ x.rs := List.mem_append_right _ (List.mem_append_left _
  (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))

theorem lp_rs (hi : i < x.cnt) : (x.lp i, 8 * (x.live i).length) ∈ x.rs := List.mem_append_right _
  (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

/-- The frame and 48 bytes below it. -/
theorem Cx.stk_low (C : Cx D x k ka kf kr kl N0 c m0 γ d) : StkReg D m0 d (lowB m0, 376) := by
  have h0 := C.pre.stack
  have hN : 368 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) C.at_.roomLay
  have h1 := h0.1
  have h2 := h0.2.1
  refine ⟨⟨fun j hj => C.stk_map (low_stk h0 hN hj), ?_⟩, show 0 < 376 by decide, fun q hq => low_in h0 hN hq⟩
  show (lowB m0).toNat + 376 ≤ 2 ^ 64
  rw [low_toNat h0 hN]
  omega

/-- **From a coset to `run_layers`' entry.** -/
theorem enter_layers (R : CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i st) (hi : i < x.cnt) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe)
      (Laid k x m0 line.1 i (octL x m0 (cellOf D c) line.1 t o) st.data.dmem) st := by
  have H := R.loop
  have C := H.cx
  have W := C.at_.words
  have I := W.coset i hi
  have hrec := rec_rs hi
  have hdeep : (x.aDeep, 8) ∈ x.rs := env_rs (by simp)
  have hstart : (x.aStart, 8) ∈ x.rs := env_rs (by simp)
  have hrs : ∀ p ∈ [(x.recAt i, 48), (x.aDeep, 8), (x.aStart, 8)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact C.ro hrec (Nat.zero_lt_succ _)
    · exact C.ro hdeep (Nat.zero_lt_succ _)
    · exact C.ro hstart (Nat.zero_lt_succ _)
  have hro : ∀ r, 0 < r → r ≤ [(x.recAt i, 48), (x.aDeep, 8), (x.aStart, 8)].length → r ∈ [1, 2, 3] :=
    fun r h1 h2 => by
      simp only [List.length_cons, List.length_nil] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((lowB m0, 376) :: [(x.recAt i, 48), (x.aDeep, 8), (x.aStart, 8)]) [1, 2, 3]
    (fun _ => 0) (Host.addrOf (k + 190)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_low hrs hro
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have fl : ∀ {o' : Nat} {v : BitVec 64}, (o', v) ∈ octL x m0 (cellOf D c) line.1 t o → E.load 0 (48 + o') 8 = v :=
    fun h => Frame.loadLow (by rw [hE0]; exact H.frame) (by rw [hE]; rfl) h
  have f1 : E.load 0 208 8 = x.aDeep := fl (o' := 160) (by simp [octL, bodyW, restW, proW])
  have f2 : E.load 0 200 8 = x.aStart := fl (o' := 152) (by simp [octL, bodyW, restW, proW])
  have f3 : E.load 0 216 8 = x.ntt := fl (o' := 168) (by simp [octL, bodyW, restW, proW])
  have f4 : E.load 0 152 8 = x.scr line.1 := fl (o' := 104) (by simp [octL, bodyW, restW])
  have f5 : E.load 0 96 8 = BitVec.ofNat 64 (x.rows * 64) := fl (o' := 48) (by simp [octL, bodyW, restW])
  have f6 : E.load 0 136 8 = line.1 := fl (o' := 88) (by simp [octL, bodyW, restW])
  have g1 : E.load 1 16 8 = BitVec.ofNat 64 (x.coset i) := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.recAt i) (r := 48) hrec I.coset (by decide))
  have g2 : E.load 1 32 8 = x.lp i := by
    rw [hE]
    exact load_addr (C.word (a := x.recAt i) (r := 48) hrec I.lp (by decide))
  have g3 : E.load 1 40 8 = BitVec.ofNat 64 (x.live i).length := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.recAt i) (r := 48) hrec I.len (by decide))
  have g4 : E.load 2 0 8 = BitVec.ofNat 64 x.p.deepStart := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aDeep) (r := 8) hdeep W.deep (by decide))
  have g5 : E.load 3 0 8 = BitVec.ofNat 64 x.p.start := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aStart) (r := 8) hstart W.start (by decide))
  have hb0 : E.regions[0]? = some (lowB m0, 48 + 328) := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hm : Match E sQ st.data := by
    rw [hE] at f1 f2 ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨H.rsp.trans (low_fr m0 8).symm, R.rbx.trans (ofInt_zero _),
      trivial⟩ trivial trivial ⟨f1.trans (ofInt_zero _), f2.trans (ofInt_zero _), trivial⟩
  have r0 : (Sym.ptr 0 0).eval E = lowB m0 := by
    rw [hE]
    exact (ofInt_zero _).symm
  have r1 : (Sym.ptr 1 0).eval E = x.recAt i := by
    rw [hE]
    exact (ofInt_zero _).symm
  obtain ⟨S0, hw, ok, hr⟩ := wQ_ok
  have fin : ∀ s : MachineState, Match E S0 s.data → s.pc = Kraken.label! runLayersLabel →
      retOf s.data = Host.addrOf (k + 190) →
      Laid k x m0 line.1 i (octL x m0 (cellOf D c) line.1 t o) st.data.dmem s := by
    intro s hm' hpc hret
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 48) hm' hwf (low_fr m0) hb0 ok (by rw [hE0]; exact H.frame) (nw := [])
      (fun n hn => absurd hn List.not_mem_nil) (fun v hv => .inl (by
        simp only [layWs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)) rfl
    rw [hE0] at u2 u3
    obtain ⟨-, -, w3, -⟩ := slots_leaf hm' hwf hb0 ok
    have g : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ ([(.rsp, .ptr 0 0), (.rdi, .load 0 216 8), (.rsi, .load 0 152 8),
        (.rdx, .load 0 96 8), (.rcx, .load 0 136 8), (.r8, .load 0 96 8), (.r9, .load 2 0 8),
        (.rbx, .ptr 1 0)] : List (Reg64 × Sym)) → reg s.data r = v.eval E := fun h => regs_get hm' hr h
    have hsp : rspOf s.data = lowB m0 := (g (r := .rsp) (v := .ptr 0 0) (by simp)).trans r0
    have arg : ∀ {j : Nat} {w : Sym} {v : Nat}, (8 * j, w) ∈ layWs → 8 * j + 8 ≤ 376 → w.eval E = BitVec.ofNat 64 v →
        v < 2 ^ 64 → stackArg s.data j = v := fun {j w v} h1 h2 h3 h4 => by
      have e := (w3 _ h1 h2).2
      rw [h3, toNat_ofNat_lt h4] at e
      show wordOf s.data.dmem (rspOf s.data + BitVec.ofNat 64 (8 * j)) 8 = v
      rw [hsp]
      exact e
    exact ⟨hpc, hret, hsp, hm'.df.trans (hdE.trans H.df), u2, u3, u1,
      (g (r := .rbx) (v := .ptr 1 0) (by simp)).trans r1, (g (r := .rdi) (v := .load 0 216 8) (by simp)).trans f3,
      (g (r := .rsi) (v := .load 0 152 8) (by simp)).trans f4, (g (r := .rdx) (v := .load 0 96 8) (by simp)).trans f5,
      (g (r := .rcx) (v := .load 0 136 8) (by simp)).trans f6, (g (r := .r8) (v := .load 0 96 8) (by simp)).trans f5,
      (g (r := .r9) (v := .load 2 0 8) (by simp)).trans g4,
      arg (j := 1) (w := .lit 64) (by simp [layWs]) (by decide) rfl (by decide),
      arg (j := 2) (w := .load 3 0 8) (by simp [layWs]) (by decide) g5 W.start.1,
      arg (j := 3) (w := .load 3 0 8) (by simp [layWs]) (by decide) g5 W.start.1,
      arg (j := 4) (w := .load 1 16 8) (by simp [layWs]) (by decide) g1 I.coset.1,
      arg (j := 5) (w := .load 1 32 8) (by simp [layWs]) (by decide)
        (g2.trans (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm) (x.lp i).isLt,
      arg (j := 6) (w := .load 1 40 8) (by simp [layWs]) (by decide) g3 I.len.1⟩
  subst hE
  refine go C.at_.code hw hwf ⟨rfl, trivial⟩ (rd_ro C.stk_low hrs) (wr_ro C.stk_low hro) R.pc hm ⟨?_, trivial⟩
  rintro s ⟨hm', -, hpc'⟩
  exact .done _ (fin s hm' hpc'.1 hpc'.2)

/-- **`run_layers` on a coset**: from the coset to its return. -/
theorem layers_call (R : CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i st) (hi : i < x.cnt) (hhi : t < c.stop)
    (ho : o < x.n / 8) : Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => D.stop s ∨
      Back D x k c m0 γ line.1 t o i (octL x m0 (cellOf D c) line.1 t o) st.data.dmem s) st := by
  have H := R.loop
  have C := H.cx
  have hS := C.at_.shape
  have h0 := C.pre.stack
  have hroom : D.rt.budget + N0 + 368 ≤ D.S := C.at_.roomLay
  have hN : 368 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) hroom
  have T := hS.coset i hi
  have I := C.at_.words.coset i hi
  have hLs := T.some
  have hwd := H.words
  have hlnw := H.lnw
  have hw : x.words = x.rows * 128 := rfl
  have hrp := hS.rows_pos
  have hsub8 := hS.sub8
  have hdim := hS.dim
  have hst := hS.start
  have hdp := hS.deep
  have hls : x.ls = x.p.logD - x.p.deepStart := rfl
  have ht8 : t < 2 ^ x.ls / 8 := by
    have := C.co.2.1
    rw [C.at_.tasks] at this
    omega
  have hlpR := lp_rs hi
  refine (toRun (enter_layers R hi)).bindR fun s1 L => ?_
  have hsame1 : SameOutside st.data.dmem s1.data.dmem (scratchRet m0 D.S) := L.same.mono fun q hq => low_in h0 hN hq
  have C1 := C.move L.kept (hsame1.mono fun q hq => jWr_stk hq)
  -- the two halves of the lines
  have escr : (x.scr line.1).toNat = line.1.toNat + 8 * (x.rows * 64) := toNat_add_ofNat _ _ (by omega)
  have hbuf : ∀ q, InRange (x.scr line.1) (8 * (x.rows * 64)) q → InWords (γ.tok c.worker) q := fun q hq =>
    lines_words H.tok (Nat.lt_of_lt_of_le (ProverX64V3Clmul.Ntt.GatheredRun.part_in (o := 8 * (x.rows * 64))
      (Nat.le_refl _) hq) (by unfold lineBytes; omega))
  have hstg : ∀ q, InRange line.1 (8 * (x.rows * 64)) q → InWords (γ.tok c.worker) q := fun q hq =>
    lines_words H.tok (Nat.lt_of_lt_of_le hq (by unfold lineBytes; omega))
  have hbn : NoWrap (x.scr line.1) (8 * (x.rows * 64)) := by
    unfold NoWrap
    omega
  have hsn : NoWrap line.1 (8 * (x.rows * 64)) := by
    unfold NoWrap
    omega
  have hmap : ∀ {a : BitVec 64}, (∀ q, InRange a (8 * (x.rows * 64)) q → InWords (γ.tok c.worker) q) →
      Mapped s1.data.dmem a (8 * (x.rows * 64)) := fun h u hu =>
    (C1.facts (jWr_tok (h _ (ProverAsm.Runtime.inRange_ofLt hu)))).2.1
  obtain ⟨xs, hxl, hxs⟩ := words_at (d := s1.data.dmem) (a := x.scr line.1) (n := x.rows * 64) (hmap hbuf) hbn
  have hyl : (stageL x t o).length = x.rows * 64 := List.length_ofFn
  have hys : KsAt s1.data.dmem line.1 (stageL x t o) :=
    ProverAsm.Commit.X64.Keep.ksAt_ofFn (f := fun r l => stageFill (rebuildGp x.p) x.msg x.nLanes t o r l) hsn
      fun r hr l hl u hu => by
        refine (hsame1 _ (C.tok_stk (hstg _ ?_))).trans (R.staged r hr l hl u hu)
        rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
        rw [off, ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_ofLt (by omega)
  -- the callee's stack
  have hcs : ∀ q, scratchRet s1.data (D.rt.budget + N0) q → scratchRet m0 D.S q := fun q hq =>
    callee_stk h0.1 h0.2.1 L.rsp hroom hq
  have hsk : StackOk s1.data (D.rt.budget + N0) := by
    have h1 := h0.1
    have h2 := h0.2.1
    have e := low_toNat h0 hN
    exact ⟨by rw [L.rsp, e]; omega, by rw [L.rsp, e]; omega, fun j hj => C1.stk_map (hcs _
      (ProverAsm.Runtime.inRange_ofLt hj))⟩
  have hb0 : 0 < 8 * (layArgs x line.1 xs t o i).buf.length := by
    show 0 < 8 * xs.length
    omega
  have hbq : ∀ q, InRange (layArgs x line.1 xs t o i).bufPtr (8 * (layArgs x line.1 xs t o i).buf.length) q →
      InWords (γ.tok c.worker) q := fun q hq => hbuf q (by
    have hq : InRange (x.scr line.1) (8 * xs.length) q := hq
    rwa [hxl] at hq)
  -- a region that the claims share
  have shr : ∀ {q}, x.R q → ¬ scratchRet m0 D.S q ∧ ¬ InWords (γ.tok c.worker) q ∧
      s1.data.dmem.get? q = D.mem.get? q := fun {q} hq => by
    obtain ⟨h1, -, h3, -⟩ := C1.at_.use hq
    exact ⟨fun h => h1 (C1.loc h), fun h => h3 (C1.hands _ h), C1.words q hq⟩
  have shared : ∀ {b : BitVec 64} {n : Nat}, 0 < n → NoWrap b n → (∀ q, InRange b n q → x.R q) →
      OffStack s1.data (D.rt.budget + N0) b n ∧ Apart b n (x.scr line.1) (8 * xs.length) := fun {b n} hn hw hR =>
    ⟨⟨hw, apart_of hn (by omega) fun q h1 h2 => (shr (hR q h1)).1 (hcs q h2)⟩,
      apart_of hn (by omega) fun q h1 h2 => (shr (hR q h1)).2.1 (hbq q h2)⟩
  have reg_rs : ∀ {r : BitVec 64 × Nat}, r ∈ x.rs → ∀ q, InRange r.1 r.2 q → x.R q := fun hr q hq => .inl ⟨_, hr, hq⟩
  have ntt_rs : ∀ r ∈ nttRegions x.ntt x.ev x.tb x.p.logD, r ∈ x.rs := fun r hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have tab_rs : ∀ t ∈ runLayersTables, (addrOf t.1, t.2.length) ∈ x.rs := fun t ht =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  have hgm : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨g1, g2, -⟩ := C1.ghost.1.2.2.1 _ hgm
  have hgr : ∀ q, InRange (gotAddr "memcpy") 8 q → x.R q := fun q hq => .inr ⟨"memcpy", by decide, hq⟩
  have hargm : ∀ q, InRange (off (rspOf s1.data) 8) 48 q → scratchRet m0 D.S q := fun q hq => by
    have hj : (q - off (rspOf s1.data) 8).toNat < 48 := hq
    have e := BarFix.at_off (off (rspOf s1.data) 8) q
    generalize (q - off (rspOf s1.data) 8).toNat = j at hj e
    rw [← e, L.rsp, off, ProverAsm.Runtime.add_ofNat_add]
    exact low_stk h0 hN (by omega)
  have elow := low_toNat h0 hN
  have h01 := h0.1
  have h02 := h0.2.1
  have hcall : RunLayersLivePre (D.rt.budget + N0) x.p.logD x.ev x.tb (layArgs x line.1 xs t o i) s1.data :=
    { df := L.df
      align := by
        have h16 := C.pre.align
        rw [L.rsp, elow]
        omega
      stack := hsk
      tables := fun u hu => by
        have hr := tab_rs u hu
        have h1 := (C1.region hr).1
        have g := shared (runLayersTables_pos u hu) h1.2 (reg_rs hr)
        exact ⟨⟨fun j hj => (shr (reg_rs hr _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2.trans
          (C.at_.words.tabs u hu j hj), C.at_.aligned u hu⟩, h1.1, h1.2, g.1.2⟩
      tablesOff := fun u hu => apart_of hb0 (runLayersTables_pos u hu) fun q h1 h2 =>
        (shr (reg_rs (tab_rs u hu) q h2)).2.1 (hbq q h1)
      got := ⟨g1, g2⟩
      gotOff := fun q hq => ⟨fun h => (shr (hgr q hq)).1 (hcs q h), fun h => (shr (hgr q hq)).2.1 (hbq q h)⟩
      ntt := by
        rw [L.rdi]
        exact nttAt_agree C.at_.words.table fun r hr j hj =>
          (shr (reg_rs (ntt_rs r hr) _ (ProverAsm.Runtime.inRange_ofLt hj))).2.2
      nttOff := fun r hr => by
        rw [L.rdi] at hr
        have hp : 0 < r.2 := by
          simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact (by decide : 0 < nttBytes)
          · exact Nat.mul_pos (by decide) (nttEvals_pos (by omega))
          · exact Nat.mul_pos (by decide) (by omega)
        exact shared hp (C.at_.nw r (ntt_rs r hr)) (reg_rs (ntt_rs r hr))
      rsi := L.rsi
      rdx := by
        show (reg s1.data .rdx).toNat = xs.length
        rw [L.rdx, toNat_ofNat_lt (by omega), hxl]
      buf := hxs
      bufOff := ⟨by
        show NoWrap (x.scr line.1) (8 * xs.length)
        rw [hxl]
        exact hbn, apart_of hb0 (by omega) fun q h1 h2 => C1.tok_stk (hbq q h1) (hcs q h2)⟩
      len := hxl
      pos := show 0 < 64 by decide
      src := by
        show reg s1.data .rcx = line.1 ∧ line.1 ≠ 0 ∧ (reg s1.data .r8).toNat = (stageL x t o).length ∧
          (stageL x t o).length = xs.length ∧ KsAt s1.data.dmem line.1 (stageL x t o) ∧
          OffStack s1.data (D.rt.budget + N0) line.1 (8 * (stageL x t o).length) ∧
          Apart line.1 (8 * (stageL x t o).length) (x.scr line.1) (8 * xs.length)
        rw [hyl, hxl]
        refine ⟨L.rcx, ?_, by rw [L.r8, toNat_ofNat_lt (by omega)], rfl, hys, ⟨hsn, apart_of (by omega) (by omega)
          fun q h1 h2 => C1.tok_stk (hstg q h1) (hcs q h2)⟩, ?_⟩
        · have hb : lineBlock line ∈ γ.tok c.worker := by rw [H.tok]; exact mem_lineTok.2 ⟨rfl, by omega⟩
          exact (C.ghost.1.2.1.2.2 _ (C.ghost.2.1 _ C.co.2.2 _ hb)).2.2.1
        · unfold Apart
          omega
      r9 := by
        show (reg s1.data .r9).toNat = x.p.deepStart
        rw [L.r9, toNat_ofNat_lt (by omega)]
      args := ⟨L.a1, L.a2, L.a3, L.a4⟩
      live := by
        have hw := shared (by omega) (C.at_.nw _ hlpR) (reg_rs hlpR)
        exact ⟨L.a5, T.lpNe, L.a6, fun j hj => C1.usize (I.live j hj) hlpR
          (show 8 * j + 8 ≤ 8 * (x.live i).length by omega), T.sorted, T.row, hw.1, hw.2⟩
      argsMap := fun j hj => C1.stk_map (hargm _ (ProverAsm.Runtime.inRange_ofLt hj))
      argsOff := ⟨by
        show (rspOf s1.data).toNat + 56 ≤ 2 ^ 64
        rw [L.rsp, elow]
        omega, apart_of (by decide) hb0 fun q h1 h2 => C1.tok_stk (hbq q h2) (hargm q h1)⟩
      layers := ⟨Nat.le_refl _, hst, hdp, hdim, T.lt⟩ }
  -- the call's entry has `RunLayersPre`'s clauses on the GOT slot: the source is the worker's line
  have _hG : ProverX64V3Clmul.Ntt.GatheredRun.LayersGot (D.rt.budget + N0) (layArgs x line.1 xs t o i) s1.data :=
    hcall.layersGot fun s hs q hq hq' => by
      have hs' : some (line.1, stageL x t o) = some s := hs
      obtain rfl := Option.some.inj hs'
      have hq'' : InRange line.1 (8 * (stageL x t o).length) q := hq'
      rw [hyl] at hq''
      exact (shr (hgr q hq)).2.1 (hstg q hq'')
  have G := C.at_.layers x.p.logD x.ev x.tb (layArgs x line.1 xs t o i) D.rt (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) s1.data
    hcall (fun q hq => ?_) fun q hq => ?_
  · have es : (⟨s1.data, Kraken.label! runLayersLabel⟩ : MachineState) = s1 := by
      show _ = (⟨s1.data, s1.pc⟩ : MachineState)
      rw [L.pc]
    rw [es] at G
    refine Eventually.monoR G fun s hs => ?_
    obtain ⟨p1, p2, Q⟩ := hs
    have hsame2 : SameOutside s1.data.dmem s.data.dmem fun q =>
        InRange (x.scr line.1) (8 * (x.rows * 64)) q ∨ scratch s1.data (D.rt.budget + N0) q := by
      have h := Q.same
      change SameOutside _ _ (fun q => InRange (x.scr line.1) (8 * xs.length) q ∨ _) at h
      rwa [hxl] at h
    have hk2 : Kept s1.data.dmem s.data.dmem := Q.saved.2
    refine .inr ⟨p1.trans L.ret, by rw [p2, L.rsp], Q.df, (Q.saved.1 .rbx rfl).trans L.rbx,
      fun q hq => hk2 q (L.kept q hq), fun q hq => (hsame2 q fun h => hq ?_).trans (hsame1 q fun h => hq (.inl h)),
          hbuf,
      Frame.keep L.frame (fun w hw => cosL_at (i := i) (j := 0) (cosL_sub (octL_sub hw))) fun u _ hu =>
          hsame2 _ fun h => ?_,
      fun j hj s' hs' l hl => ?_⟩
    · exact h.elim .inr fun h => .inl (hcs q (BarFix.toRet h))
    · exact h.elim (fun h => C1.tok_stk (hbuf _ h) (C1.fr_stk hu)) (fr_above h0 L.rsp (by decide) hroom hu)
    · have h := Q.rows _ (List.getElem_mem (show j < (x.live i).length from hj)) (8 * s' + l)
        (show 8 * s' + l < 64 by omega)
      rw [layers_val hS ho ht8 hi xs hj hs' hl] at h
      have ea : x.srcAt line.1 i j + BitVec.ofNat 64 (64 * s') + BitVec.ofNat 64 (8 * l) =
          off (x.scr line.1) (8 * ((x.live i)[j] * 64 + (8 * s' + l))) := by
        unfold RbArgs.srcAt off
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
          ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add]
        congr 2
        omega
      rw [ea]
      exact h
  · -- what it reads
    rcases hq with (⟨r, hr, hq⟩ | ⟨b, hb, hq⟩ | hq | hq | hq | hq) | ⟨b, hb, hq⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rw [L.rdi] at hr
        exact .inl (reg_rs (ntt_rs r hr) q hq)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
        exact .inl (reg_rs (tab_rs u hu) q hq)
    · have hb : some (line.1, stageL x t o) = some b := hb
      cases hb
      exact rd1_wr (wr1_tok (hstg q (by rwa [hyl] at hq)))
    · exact .inl (hgr q hq)
    · exact rd1_wr (wr1_tok (hbq q hq))
    · exact rd1_wr (wr1_stk (hcs q hq))
    · exact rd1_wr (wr1_stk (hargm q hq))
    · have hb : some (x.lp i, x.live i) = some b := hb
      cases hb
      exact .inl (reg_rs hlpR q hq)
  · -- what it writes
    rcases hq with hq | hq
    · exact wr1_tok (hbq q hq)
    · exact wr1_stk (hcs q (BarFix.toRet hq))

/-! ## The coset -/

/-- **From `run_layers`' return to the coset's first row.** -/
theorem rows_start (R : CosAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i st) (hi : i < x.cnt)
    (B : Back D x k c m0 γ line.1 t o i (octL x m0 (cellOf D c) line.1 t o) st.data.dmem s) (hlo : c.start ≤ t)
    (hhi : t < c.stop) (ho : o < x.n / 8) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe)
        (fun s' => RowAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i 0 s') s := by
  have H := R.loop
  have hsW : SameOutside st.data.dmem s.data.dmem fun q => scratchRet m0 D.S q ∨ InWords (γ.tok c.worker) q ∨ x.W c q :=
    B.same.mono fun q hq => hq.imp_right fun h => .inl (B.off q h)
  have C : Cx D x k ka kf kr kl N0 c m0 γ s.data.dmem := H.cx.move1 B.kept (hsW.mono fun q hq =>
    hq.elim wr1_stk fun hq => hq.elim wr1_tok .inl)
  have I := C.at_.words.coset i hi
  have hS := C.at_.shape
  have hLs := (hS.coset i hi).some
  have hlen := I.len.1
  have hhi' := I.hi.1
  have hrec := rec_rs hi
  have hrs : ∀ p ∈ [(x.recAt i, 48)], RoReg D x c m0 γ s.data.dmem p := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact C.ro hrec (show 0 < 48 by decide)
  have hro : ∀ r, 0 < r → r ≤ [(x.recAt i, 48)].length → r ∈ [1] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.mem_singleton]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv s.data ((lowB m0, 376) :: [(x.recAt i, 48)]) [1] (fun _ => 0) 0 := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_low hrs hro
  have hE0 : E.mem0 = s.data.dmem := by rw [hE]; rfl
  have hdE : E.df = s.data.df := by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (lowB m0, 48 + 328) := by rw [hE]; rfl
  have g1 : E.load 1 0 8 = BitVec.ofNat 64 (x.start i) := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.recAt i) (r := 48) hrec I.lo (by decide))
  have g2 : E.load 1 8 8 = BitVec.ofNat 64 (x.start i + (x.live i).length) := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.recAt i) (r := 48) hrec I.hi (by decide))
  have g3 : E.load 1 32 8 = x.lp i := by
    rw [hE]
    exact load_addr (C.word (a := x.recAt i) (r := 48) hrec I.lp (by decide))
  have g4 : E.load 1 40 8 = BitVec.ofNat 64 (x.live i).length := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word (a := x.recAt i) (r := 48) hrec I.len (by decide))
  have hm : Match E sR s.data := by
    rw [hE]
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨B.rsp, B.rbx.trans (ofInt_zero _), trivial⟩ trivial trivial trivial
  have esub : subsV.eval E = BitVec.ofNat 64 (x.live i).length := by
    have h : (SBool.not (.cmp .ult .W64 (.load 1 8 8) (.load 1 0 8))).eval E = true := by
      show (!(low .W64 (E.load 1 8 8)).ult (low .W64 (E.load 1 0 8))) = true
      rw [low_W64, low_W64, g1, g2]
      show (!decide ((BitVec.ofNat 64 (x.start i + (x.live i).length)).toNat < (BitVec.ofNat 64 (x.start i)).toNat)) =
          true
      rw [toNat_ofNat_lt hhi', toNat_ofNat_lt (by omega), decide_eq_false (by omega)]
      rfl
    show (if (SBool.not (.cmp .ult .W64 (.load 1 8 8) (.load 1 0 8))).eval E then
      BinOp.apply .sub .W64 (E.load 1 8 8) (E.load 1 0 8) else BitVec.ofNat 64 0) = _
    rw [h, ite_eq_left rfl, g1, g2, ProverX64V3Clmul.Ntt.HandOver.sub_ofNat (by omega) (by omega),
        Nat.add_sub_cancel_left]
  have erow : rowsV.eval E = BitVec.ofNat 64 (x.live i).length := by
    show (if (SBool.cmp .ult .W64 (.load 1 40 8) subsV).eval E then E.load 1 40 8 else subsV.eval E) = _
    rw [g4, esub, ite_self]
  have enone : cNoRowV.eval E = false := by
    show (low .W64 (BinOp.apply .and .W64 (rowsV.eval E) (rowsV.eval E)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [erow]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [toNat_ofNat_lt hlen, BitVec.toNat_ofNat] at this
    omega
  have r1 : (Sym.ptr 1 0).eval E = x.recAt i := by
    rw [hE]
    exact (ofInt_zero _).symm
  have r8 : (Sym.ptr 0 56).eval E = fr m0 8 := by
    rw [hE]
    exact low_fr m0 8
  obtain ⟨S0, S1, hw, ok, hr⟩ := wR_ok
  have fin : ∀ s' : MachineState, Match E S1 s'.data → s'.pc = Host.addrOf (k + 226) →
      RowAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i 0 s' := by
    intro s' hm' hpc
    obtain ⟨u1, u2, u3⟩ := leaf_frame (s := 48) hm' hwf (low_fr m0) hb0 ok (by rw [hE0]; exact B.frame)
      (nw := cosW x i) (fun n hn => by
        simp only [cosW, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · exact ⟨(144, .ptr 1 0), by simp, rfl, r1⟩
        · exact ⟨(304, .load 1 0 8), by simp, rfl, g1⟩
        · exact ⟨(296, rowsV), by simp, rfl, erow⟩
        · exact ⟨(288, .load 1 32 8), by simp, rfl, g3⟩) (fun v hv => .inr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp [cosW])) rfl
    rw [hE0] at u2 u3
    have hs2 : SameOutside s.data.dmem s'.data.dmem fun q => scratchRet m0 D.S q := u3.mono fun q hq =>
        C.stk_low.2.2 q hq
    have hall : SameOutside st.data.dmem s'.data.dmem fun q => scratchRet m0 D.S q ∨
        InRange (x.scr line.1) (8 * (x.rows * 64)) q := fun q hq =>
      (hs2 q fun h => hq (.inl h)).trans (B.same q hq)
    have hallW : SameOutside st.data.dmem s'.data.dmem fun q => scratchRet m0 D.S q ∨
        InWords (γ.tok c.worker) q ∨ x.W c q := hall.mono fun q hq => hq.imp_right fun h => .inl (B.off q h)
    have hk : Kept st.data.dmem s'.data.dmem := fun q hq => u2 q (B.kept q hq)
    have hlnw := H.lnw
    have hwd := H.words
    have hw8 : x.words = x.rows * 128 := rfl
    have escr : (x.scr line.1).toNat = line.1.toNat + 8 * (x.rows * 64) := toNat_add_ofNat _ _ (by
      have := hS.rows_pos
      omega)
    refine ⟨hpc, regs_get hm' hr (r := .rbx) (v := .lit 0) (by simp), H.next hk hallW ((regs_get hm' hr (r := .rsp)
      (v := .ptr 0 56) (by simp)).trans r8) (hm'.df.trans (hdE.trans B.df)) u1 ?_, ?_, ?_⟩
    · refine H.held.keep fun r hr' _ l hl _ u hu => hall _ fun h => ?_
      have hq := C.at_.outU (row_in hr' (word_in hl hu))
      exact h.elim (fun h => hq.1 (C.loc h)) fun h => hq.2.2.1 (C.hands _ (B.off _ h))
    · intro r hr' l hl u hu
      refine (hall _ fun h => ?_).trans (R.staged r hr' l hl u hu)
      rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
      rw [off, ProverAsm.Runtime.add_ofNat_add] at h
      have hlt : 8 * (r * 64 + l) + u < 8 * (x.rows * 64) := by omega
      rcases h with h | h
      · exact H.cx.tok_stk (lines_words H.tok (ProverAsm.Runtime.inRange_ofLt (by unfold lineBytes; omega))) h
      · rw [NativeRustcX64.Sym.inRange_iff (by omega), escr, toNat_add_ofNat _ _ (by omega)] at h
        omega
    · intro j hj s2 h2 l hl u hu
      refine (hs2 _ fun h => ?_).trans (B.baked j hj s2 h2 l hl u hu)
      have hq := (LineIx.src ⟨hlo, hhi, ho, hi, hj⟩ hS h2 H.tok H.words).1 (8 * l + u) (by
        rw [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
        omega)
      rw [← ProverAsm.Runtime.add_ofNat_add] at hq
      exact C.tok_stk hq h
  subst hE
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ (rd_ro C.stk_low hrs) (wr_ro C.stk_low hro) B.pc hm
    ⟨?_, ?_, trivial⟩
  · rintro s' ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (enone.symm.trans h1) (by decide)
  · rintro s' ⟨hm', -, hpc'⟩
    exact .done _ (fin s' hm' hpc')

end

end

#guard_axioms layers_val
#guard_axioms layers_call
#guard_axioms rows_start

end ProverX64V3Clmul.Ntt.Rebuild
