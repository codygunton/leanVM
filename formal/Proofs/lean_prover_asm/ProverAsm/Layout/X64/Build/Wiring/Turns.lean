module

public import ProverAsm.Layout.X64.Build.Wiring.Edge
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: an owner list's loop

The three loops (4401, 4465, 4534) turn the entries `(source, adj)` of the one list to the owners of a side's blocks, 24
bytes each. `loop_run`: from the loop's start to its end, for each of the three, given one walk of a turn for each
source below 8 (`TurnOk`, in `Owners.lean`).
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Protocol.Verifier (globalColumnBases)

@[expose] public section

/-! ## The checks of a turn -/

/-- The ghosts after a turn. The owner's region begins 16 bytes below the code's pointer. -/
def turnS : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.var 40) (.lit 1)), (41, .ptr 8 16), (42, .bin .sub .W64 (.ptr 9 40) (.lit 16)),
    (45, .bin .add .W64 (.lit 18446744073709551600) (.var 45))]

/-- The writes of a turn: the frame's, and the owner. -/
def limT : List (Nat × Nat × Nat) := limF ++ [(9, 0, 24)]

/-- The turn was the last of `n`. -/
def cntS (n : Nat) : SBool := .cmp .eq .W64 (.lit n) (.bin .add .W64 (.var 40) (.lit 1))

/-- The word `t` is written at `o` of the owner. -/
def putOk (S : SState) (o t : Nat) : Bool :=
  (List.range 8).all fun i => findWrite 9 (o + i) S.mem == some (.lit t, i)

/-- The owner of a block with the source `v` is written. -/
def ownOk (S : SState) (v : Nat) : Bool :=
  if 2 ≤ v then putOk S 0 1 && putOk S 8 (v - 2) && putOk S 16 (globalColumnBases.getD (v - 2) 0) else putOk S 0 0

/-- **A turn at the source `v`** from the cut `l`: the list's end (`dead`), the last turn, to `e`, and the others. -/
def TurnOk (l e : Cut2) (n : Nat) (dead : SBool) (v : Nat) : Prop :=
  ∃ S0 S1 S2, run code jt cuts l.i (srcC l v).S = some [⟨[(dead, true)], S0, .at e.i⟩,
      ⟨[(cntS n, true), (dead, false)], S1, .at e.i⟩, ⟨[(cntS n, false), (dead, false)], S2, .at l.i⟩] ∧
    edgeOk2 turnS (srcC l v) e 8 S1 limT = true ∧ edgeOk2 turnS (srcC l v) l 8 S2 limT = true ∧
    ownOk S1 v = true ∧ ownOk S2 v = true

/-- The push side's loop is at the end of the one list: no byte is left. -/
def dead1 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 45) (.var 45)) (.lit 0)

/-- The other loops are at the end of the one list: the next entry is its end. -/
def dead2 : SBool := .cmp .eq .W64 (.ptr 8 0) (.var 46)

/-! ## The invariant -/

/-- **The ghosts before turn `i`** of the loop that begins at entry `E` of the one list and writes the owners at `O`,
with the ghosts `g0` at its start. -/
structure Turn (E : Nat) (O : BitVec 64) (g0 : Nat → BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ j < 40, g j = g0 j
  ix : g 40 = BitVec.ofNat 64 i
  entry : g 41 = g0 36 + BitVec.ofNat 64 (16 * (E + i))
  owner : g 42 = O + BitVec.ofNat 64 (24 * i)
  last : g 46 = g0 36 + BitVec.ofNat 64 (16 * nAll)
  left : E = 0 → g 45 = BitVec.ofNat 64 (16 * nAll - 16 * i)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {rest : List (BitVec 64 × List UInt8)} {l e : Cut2} {bs all : List UInt8}
  {g g0 : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {E n i v : Nat} {O : BitVec 64} {dead : SBool}

/-- What stays through the loop: the two blocks, and the other strings in other blocks than the owners'. -/
structure Around (new : List (BitVec 64 × Nat)) (rest : List (BitVec 64 × List UInt8)) (L O : BitVec 64) (n : Nat)
    (all : List UInt8) : Prop where
  list : (L, 16 * nAll) ∈ new
  owners : (O, 24 * n) ∈ new
  ne : (L, 16 * nAll) ≠ (O, 24 * n)
  all : (L, all) ∈ rest
  rest : ∀ t ∈ rest, ∃ b ∈ new, b ≠ (O, 24 * n) ∧ TxtIn t b

theorem srcC_shape (hl : Shape l rsL) : Shape (srcC l v) rsL := ⟨hl.rs, hl.labels, hl.born, hl.vregs, hl.aliases⟩

/-- The two regions of a turn. -/
theorem turn_region {A : Cut2} (hl : Shape A rsL) {d : MachineData} :
    (A.envAt k g d).regions[8]? = some (g 41, 16) ∧ (A.envAt k g d).regions[9]? = some (g 42, 24) := by
  constructor <;> · show (A.rs.map _)[_]? = _; rw [hl.rs]; rfl

/-- A word that the turn wrote. -/
theorem put_word (hA : Atc k m0 (srcC l v) g st) (hl : Shape l rsL)
    (hm : Match ((srcC l v).envAt k g st.data) Sy st'.data) {o t : Nat} (ho : o + 8 ≤ 24) (ht : t < 2 ^ 64)
    (hw : putOk Sy o t = true) : HasWord (bytesOf st'.data.dmem (g 42) 24) o t := by
  have _ := hA
  have hr := (turn_region (k := k) (g := g) (d := st.data) (srcC_shape (v := v) hl)).2
  refine hasWord_of ht (bytes_word ht fun i hi => ?_) ho
  rw [hm.mem 9 _ _ hr (o + i) (by omega)]
  unfold memByte
  have := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at this
  rw [this]
  rfl

/-- **The run after a turn's writes.** -/
theorem turn_write (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hl : Shape l rsL) (hA : Atc k m0 (srcC l v) g st)
    (hT : Turn E O g0 i g) (hi : i < n) (hv : v < 8) (hR : Run rt S σ0 m0 old new ((O, bs) :: rest) σ st.data)
    (hbs : bs.length = 24 * i) (hr : Around new rest (g0 36) O n all)
    (hm : Match ((srcC l v).envAt k g st.data) Sy st'.data) (hw : writesWithin Sy limT = true)
    (ho : ownOk Sy v = true) : ∃ b, b.length = 24 ∧ OwnerB b 0 (ownOf v) ∧
      Run rt S σ0 m0 old new ((O, bs ++ b) :: rest) σ st'.data := by
  have hreg := (turn_region (k := k) (g := g) (d := st.data) (srcC_shape (v := v) hl)).2
  obtain ⟨hG, hat, hin⟩ := good_part hR.heap.rtAt (hR.heap.mem_live hr.owners) hT.owner (n := 24) (by dsimp only; omega)
    (by decide)
  dsimp only at hat hin
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have h17 : (srcC l v).rs[0]? = some (17, 2896) := by
    show l.rs[0]? = _
    rw [hl.rs]
    rfl
  -- the writes
  have hW : ∀ q, InLim ((srcC l v).envAt k g st.data) limT q → Stk S m0 q ∨ InRange (g 42) 24 q := fun q hq => by
    rcases inLim_append.mp hq with hq | ⟨p, hp, b, sz, hb, h1, h2⟩
    · exact .inl (limF_stk h0 hS hA h17 hq)
    · obtain rfl := List.mem_singleton.mp hp
      rw [hreg] at hb
      cases hb
      refine .inr ((NativeRustcX64.Sym.inRange_iff hG.noWrap).mpr ?_)
      dsimp only at h1 h2
      omega
  refine ⟨bytesOf st'.data.dmem (g 42) 24, bytesOf_length _ _ _, ?_, hR.write h0 hso hk hm.df
    (fun q hq => (hW q hq).imp_right fun hq => ⟨_, hr.owners, hin q hq⟩) fun t ht => ?_⟩
  · unfold ownOk at ho
    unfold ownOf
    by_cases h2 : 2 ≤ v
    · rw [ite_eq_left h2] at ho ⊢
      simp only [Bool.and_eq_true] at ho
      have hb : globalColumnBases.getD (v - 2) 0 < 2 ^ 64 := by
        have : ∀ j < 6, globalColumnBases.getD j 0 < 2 ^ 64 := by decide +kernel
        exact this _ (by omega)
      exact ⟨put_word hA hl hm (by decide) (by decide) ho.1.1, put_word hA hl hm (by decide) (by omega) ho.1.2,
        put_word hA hl hm (by decide) hb ho.2⟩
    · rw [ite_eq_right h2] at ho ⊢
      exact put_word hA hl hm (by decide) (by decide) ho
  · rcases List.mem_cons.mp ht with rfl | ht
    · refine .inr ⟨⟨_, hr.owners, TxtIn.self _ _ ?_⟩, ?_⟩
      · rw [List.length_append, hbs, bytesOf_length]
        dsimp only
        omega
      · refine bytesAt_append (fun j hj => ?_) ?_
        · refine (hso _ fun hq => ?_).trans ((hR.heap.txt _ List.mem_cons_self).2 j hj)
          rcases hW _ hq with hq | hq
          · exact hR.txt_stk h0 List.mem_cons_self hj hq
          · rw [NativeRustcX64.Sym.inRange_iff hG.noWrap, hat] at hq
            have hlv := (hR.heap.rtAt.2.1.2.2 _ (hR.heap.mem_live hr.owners)).2.2.2.2.2
            dsimp only at hlv hj hq
            rw [toNat_add_ofNat _ _ (by omega)] at hq
            omega
        · rw [hbs, ← hT.owner]
          exact bytesAt_self fun j hj => hk _ (hA.wf.mapped 9 _ _ hreg j hj)
    · refine .inl ⟨List.mem_cons_of_mem _ ht, fun j hj hq => ?_⟩
      rcases hW _ hq with hq | hq
      · exact hR.txt_stk h0 (List.mem_cons_of_mem _ ht) hj hq
      · obtain ⟨b, hb, hne, htb⟩ := hr.rest t ht
        exact hR.heap.off_block (hR.heap.mem_live hb) (hR.heap.mem_live hr.owners) hne (htb.byte hj) (hin _ hq)

/-- The ghosts after a turn. -/
theorem turn_ghosts (hl : Shape l rsL) (hT : Turn E O g0 i g) (hi : i < 167) :
    Turn E O g0 (i + 1) (gOf turnS ((srcC l v).envAt k g st.data)) := by
  obtain ⟨h8, h9⟩ := turn_region (k := k) (g := g) (d := st.data) (srcC_shape (v := v) hl)
  have e40 : gOf turnS ((srcC l v).envAt k g st.data) 40 = BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 1) := rfl
  have e41 : gOf turnS ((srcC l v).envAt k g st.data) 41 =
      ((srcC l v).envAt k g st.data).base 8 + BitVec.ofNat 64 16 := rfl
  have e42 : gOf turnS ((srcC l v).envAt k g st.data) 42 = BinOp.apply .sub .W64
      (((srcC l v).envAt k g st.data).base 9 + BitVec.ofNat 64 40) (BitVec.ofNat 64 16) := rfl
  have e45 : gOf turnS ((srcC l v).envAt k g st.data) 45 =
      BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 45) := rfl
  have e46 : gOf turnS ((srcC l v).envAt k g st.data) 46 = g 46 := rfl
  refine ⟨fun j hj => (gOf_low (N := 40) (by decide +kernel) j hj).trans (hT.keep j hj), ?_, ?_, ?_, ?_, fun he => ?_⟩
  · rw [e40, add64, hT.ix, ← BitVec.ofNat_add]
  · rw [e41, Env.base_eq h8, hT.entry, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [e42, Env.base_eq h9, hT.owner, sub64, BitVec.sub_eq_iff_eq_add, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
  · rw [e46, hT.last]
  · rw [e45, add64, hT.left he, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, show nAll = 167 from rfl]
    omega

theorem dead1_no {d : MachineData} (hT : Turn 0 O g0 i g) (hi : i < 167) :
    dead1.eval ((srcC l v).envAt k g d) = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 45) (g 45)) (BitVec.ofNat 64 0) = false
  rw [eq64, and64, BitVec.and_self, hT.left rfl, beq_eq_false_iff_ne]
  intro h
  have := ofNat_inj (by show 16 * 167 - _ < _; omega) (by decide) h
  have hn : nAll = 167 := rfl
  omega

theorem dead2_no {d : MachineData} (hl : Shape l rsL) (hT : Turn E O g0 i g) (hi : E + i < 167) :
    dead2.eval ((srcC l v).envAt k g d) = false := by
  show CmpOp.apply .eq .W64 (((srcC l v).envAt k g d).base 8 + BitVec.ofNat 64 0) (g 46) = false
  rw [eq64, Env.base_eq (turn_region (srcC_shape hl)).1, hT.entry, hT.last, beq_eq_false_iff_ne]
  intro h
  rw [BitVec.add_zero] at h
  have := ofNat_inj (by omega) (by decide) (BitVec.add_left_cancel h)
  have hn : nAll = 167 := rfl
  omega

/-- **One turn.** -/
theorem turn_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hl : Shape l rsL) (he : Shape e [])
    (hlb : l.bounds = []) (heb : e.bounds = []) (hW : TurnOk l e n dead v) (hA : Atc k m0 l g st)
    (hT : Turn E O g0 i g) (hi : i < n) (hE : E + n ≤ 167) (hv : v < 8)
    (hdead : dead.eval ((srcC l v).envAt k g st.data) = false)
    (hR : Run rt S σ0 m0 old new ((O, bs) :: rest) σ st.data) (hbs : bs.length = 24 * i)
    (hr : Around new rest (g0 36) O n all) (hsrc : HasWord all (16 * (E + i)) v) :
    Eventually (step1 Host.exe) (fun st' => ∃ g' b, b.length = 24 ∧ OwnerB b 0 (ownOf v) ∧ Turn E O g0 (i + 1) g' ∧
      Run rt S σ0 m0 old new ((O, bs ++ b) :: rest) σ st'.data ∧
      (i + 1 = n ∧ Atc k m0 e g' st' ∨ i + 1 < n ∧ Atc k m0 l g' st')) st := by
  obtain ⟨S0, S1, S2, hrun, ok1, ok2, own1, own2⟩ := hW
  have hls := srcC_shape (v := v) hl
  have hA' : Atc k m0 (srcC l v) g st := hA.addWords [⟨8, 0, 8, .lit v⟩] fun w hw j hj => by
    obtain rfl := List.mem_singleton.mp hw
    have hb : (l.envAt k g st.data).base 8 = g 41 := Env.base_eq (turn_region hl).1
    have hw := hsrc.wordAt (hR.heap.txt _ (List.mem_cons_of_mem _ hr.all)).2
    rw [← hT.entry, ← BitVec.add_zero (g 41)] at hw
    dsimp only
    rw [hb]
    exact word_bytes hw hsrc.1 j hj
  have hcnt : (cntS n).eval ((srcC l v).envAt k g st.data) = decide (i + 1 = n) := by
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 1)) = _
    rw [eq64, add64, hT.ix, ← BitVec.ofNat_add]
    by_cases h : i + 1 = n
    · rw [h]
      simp
    · have : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (i + 1) := fun hh => h (ofNat_inj (by omega) (by omega) hh).symm
      simp [h, this]
  have hT' := turn_ghosts (v := v) (k := k) (st := st) hl hT (by omega)
  have within : ∀ {B : Cut2} {Sy : SState}, edgeOk2 turnS (srcC l v) B 8 Sy limT = true → writesWithin Sy limT = true :=
    fun h => by
      simp only [edgeOk2, Bool.and_eq_true] at h
      exact h.1.1.2
  have hσ : turnS.all (fun q => decide (30 ≤ q.1)) = true := by decide +kernel
  refine hA'.walk hp hrun ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have := hc.1
    dsimp only at this
    rw [hdead] at this
    cases this
  · have hc1 := hc.1
    dsimp only at hc1
    rw [hcnt, decide_eq_true_eq] at hc1
    obtain ⟨b, h1, h2, h3⟩ := turn_write h0 hS hl hA' hT hi hv hR hbs hr hm (within ok1) own1
    exact .done _ ⟨_, b, h1, h2, hT', h3, .inl ⟨hc1, hA'.jump0 h0 hS hls he hm hpc h3 ok1 hσ heb⟩⟩
  · have hc1 := hc.1
    dsimp only at hc1
    rw [hcnt, decide_eq_false_iff_not] at hc1
    obtain ⟨b, h1, h2, h3⟩ := turn_write h0 hS hl hA' hT hi hv hR hbs hr hm (within ok2) own2
    have hlt : i + 1 < n := by omega
    obtain ⟨G1, -, in1⟩ := good_part h3.heap.rtAt (h3.heap.mem_live hr.list) hT'.entry (n := 16)
      (by show _ ≤ 16 * 167; omega) (by decide)
    obtain ⟨G2, -, in2⟩ := good_part h3.heap.rtAt (h3.heap.mem_live hr.owners) hT'.owner (n := 24)
      (by dsimp only; omega) (by decide)
    have hap := apart_of_off G1.noWrap G2.noWrap G1.pos G2.pos fun q h1 h2 =>
      h3.heap.off_block (h3.heap.mem_live hr.list) (h3.heap.mem_live hr.owners) hr.ne (in1 q h1) (in2 q h2)
    refine .done _ ⟨_, b, h1, h2, hT', h3, .inr ⟨hlt, hA'.jump h0 hS hls hl hm hpc h3 ok2 hσ (fun x hx => ?_)
      (fun a c x y hne hx hy => ?_) (fun q hq => (by rw [hlb] at hq; cases hq))⟩⟩
    · simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact G1
      · exact G2
    · match a, c, hx, hy with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hx, hy => cases hx; cases hy; exact hap
      | 1, 0, hx, hy => cases hx; cases hy; exact Or.symm hap
      | 1, 1, _, _ => exact absurd rfl hne
      | _ + 2, _, hx, _ => cases hx
      | 0, _ + 2, _, hy => cases hy
      | 1, _ + 2, _, hy => cases hy

/-- **The loop**: from turn `i` to its end, where the owners of all `src` are in memory. -/
theorem loop_run (hp : Placed code k) (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hl : Shape l rsL) (he : Shape e [])
    (hlb : l.bounds = []) (heb : e.bounds = []) {src : List Nat} (hW : ∀ v < 8, TurnOk l e src.length dead v)
    (hE : E + src.length ≤ 167) (hv : ∀ v ∈ src, v < 8)
    (hdead : ∀ i < src.length, ∀ g, Turn E O g0 i g → ∀ v d, dead.eval ((srcC l v).envAt k g d) = false)
    (hr : Around new rest (g0 36) O src.length all) (hsrc : ∀ j (h : j < src.length), HasWord all (16 * (E + j)) src[j]) :
    ∀ r i, i + (r + 1) = src.length → ∀ st g bs, Atc k m0 l g st → Turn E O g0 i g →
      Owners bs ((src.take i).map ownOf) → Run rt S σ0 m0 old new ((O, bs) :: rest) σ st.data →
      Eventually (step1 Host.exe) (fun st' => ∃ g' bs', Atc k m0 e g' st' ∧ Turn E O g0 src.length g' ∧
        Owners bs' (src.map ownOf) ∧ Run rt S σ0 m0 old new ((O, bs') :: rest) σ st'.data) st := by
  intro r
  induction r with
  | zero | succ r ih =>
    intro i hir st g bs hA hT hO hR
    have hi : i < src.length := by omega
    have hbs : bs.length = 24 * i := by
      rw [hO.1, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
    refine (turn_run hp h0 hS hl he hlb heb (hW _ (hv _ (List.getElem_mem hi))) hA hT hi hE
      (hv _ (List.getElem_mem hi)) (hdead i hi g hT _ _) hR hbs hr (hsrc i hi)).bind
      fun st' ⟨g', b, h1, h2, h3, h4, h5⟩ => ?_
    have hO' : Owners (bs ++ b) ((src.take (i + 1)).map ownOf) := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append]
      exact hO.snoc h1 h2
    rcases h5 with ⟨hn, h5⟩ | ⟨hlt, h5⟩
    · rw [hn] at h3 hO'
      rw [List.take_length] at hO'
      exact .done _ ⟨g', _, h5, h3, hO', h4⟩
    · first
        | exact absurd hlt (by omega)
        | exact ih (i + 1) (by omega) st' g' _ h5 h3 hO' h4

end

end

end ProverAsm.Layout.X64.Wiring
