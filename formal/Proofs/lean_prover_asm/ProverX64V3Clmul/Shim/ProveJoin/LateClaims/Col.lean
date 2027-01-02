import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Claim
import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ColWalks
import ProverAsm.Heavy

/-!
# One column of a table becomes a claim

- `TabIn`: the six tables' claims in memory. `TabW`: the words of the frame that the loops keep. `ColAt`: the run is at a directive of the loop over table `t`'s columns with the claims `cs` so far, whose points are copied in the blocks `P`.
- `col_push`: 5964 to 5922, the claim's seven words at the end of the claims.
- `col_step`: 5927 to 5922, a column: nothing, for a virtual one, or the copy of the point in a new block and the claim.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement hiding WordAt
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Bus.TableInputs (bufBlock)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen OwnSame own_seen got_seen own_live got_own own_nodup own_eq own_apart frOf inRange_lt' clear)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxRecDepth 2000

/-- The ranges of the frame that the code writes from 5841 to 5976. -/
abbrev colL : List (Nat × Nat) := [(80, 88), (104, 128), (144, 152), (160, 168), (192, 200), (240, 264), (480, 576), (1344, 1368)]

/-- The value of a literal or a label. -/
def symVal [Kraken.Labels] : Sym → BitVec 64
  | .label l => (Kraken.label! l).toBitVec
  | .lit n => BitVec.ofNat 64 n
  | _ => 0

/-- Word `i` of the six tables' pointers. -/
def tabWord [Kraken.Labels] (i : Nat) : BitVec 64 := if i % 2 = 0 then symVal (tabData (i / 2)) else symVal (.label (tabVt (i / 2)).vtable)

/-- **The words of the frame that the loops over the tables and their columns keep**, in table `t`. -/
structure TabW [Kraken.Labels] (d : DataMem) (m0 : MachineData) (tt : BitVec 64) (t : Nat) : Prop where
  w80 : ProverAsm.Runtime.WordAt d (fr m0 80) 8 tt.toNat
  w104 : ProverAsm.Runtime.WordAt d (fr m0 104) 8 (16 * t)
  w112 : ProverAsm.Runtime.WordAt d (fr m0 112) 8 (baseOf t)
  w120 : ProverAsm.Runtime.WordAt d (fr m0 120) 8 6
  w160 : ProverAsm.Runtime.WordAt d (fr m0 160) 8 t
  tabs : ∀ i < 12, ProverAsm.Runtime.WordAt d (fr m0 (480 + 8 * i)) 8 (tabWord i).toNat

/-- A walk or a call that writes the ranges `L` keeps those words. -/
def tabOk (L : List (Nat × Nat)) : Bool := clear L 80 8 && clear L 104 8 && clear L 112 16 && clear L 160 8 && clear L 480 96
/-- And the claims' `Vec`. -/
def keepOk (L : List (Nat × Nat)) : Bool := tabOk L && clear L 240 24

theorem tabOk_iff {L : List (Nat × Nat)} (h : tabOk L = true) : clear L 80 8 = true ∧ clear L 104 8 = true ∧ clear L 112 16 = true ∧ clear L 160 8 = true ∧ clear L 480 96 = true := by
  simpa only [tabOk, Bool.and_eq_true, and_assoc] using h
theorem keepOk_iff {L : List (Nat × Nat)} (h : keepOk L = true) : tabOk L = true ∧ clear L 240 24 = true := by
  simpa only [keepOk, Bool.and_eq_true] using h

theorem clear_part {L : List (Nat × Nat)} {o n o' n' : Nat} (h : clear L o n = true) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := List.all_eq_true.mpr fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
  omega

theorem TabW.keep [Kraken.Labels] {d d' : DataMem} {m0 : MachineData} {tt : BitVec 64} {t : Nat} {L : List (Nat × Nat)} (h : TabW d m0 tt t) (hf : FrSame m0 L d d') (hc : tabOk L = true) : TabW d' m0 tt t := by
  obtain ⟨c1, c2, c3, c4, c6⟩ := tabOk_iff hc
  exact ⟨hf.word c1 (by decide) h.w80, hf.word c2 (by decide) h.w104, hf.word (clear_part c3 (by decide) (by decide)) (by decide) h.w112, hf.word (clear_part c3 (by decide) (by decide)) (by decide) h.w120, hf.word c4 (by decide) h.w160,
    fun i hi ↦ hf.word (clear_part c6 (by omega) (by omega)) (by omega) (h.tabs i hi)⟩

/-- **The six tables' claims** `ev`, their array at `tt`, in the blocks `ws` and the memory `d0`. -/
structure TabIn (ws : List (BitVec 64 × Nat)) (d0 : DataMem) (tt : BitVec 64) (ev : List (List E × List E)) : Prop where
  block : ∃ zt, 288 ≤ zt ∧ (tt, zt) ∈ ws
  points : ∀ t < 6, VecHeld ws d0 (off tt (48 * t)) (ev.getD t default).1
  values : ∀ t < 6, VecHeld ws d0 (off tt (48 * t + 24)) (ev.getD t default).2
  width : ∀ t < 6, (ev.getD t default).2.length = widthOf t

theorem usize_word {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : ProverAsm.Runtime.WordAt d a 8 n := ProverAsm.Bus.X64.wordAt_of_usizeAt h

/-- **Table `t`'s claim in a later memory.** -/
theorem TabIn.at_ {ws : List (BitVec 64 × Nat)} {d0 d : DataMem} {tt : BitVec 64} {ev : List (List E × List E)} (T : TabIn ws d0 tt ev) (hs : OwnSame ws d0 d) {t : Nat} (ht : t < 6) :
    ∃ zt pp vp, (tt, zt) ∈ ws ∧ 48 * t + 48 ≤ zt ∧ (ev.getD t default).1.length < 2 ^ 63 ∧ ProverAsm.Runtime.WordAt d (tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 8) 8 pp.toNat ∧ ProverAsm.Runtime.WordAt d (tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 16) 8 (ev.getD t default).1.length ∧
      ProverAsm.Runtime.WordAt d (tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 32) 8 vp.toNat ∧ ProverAsm.Runtime.WordAt d (tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 40) 8 (ev.getD t default).2.length ∧
      EsAt d pp (ev.getD t default).1 ∧ Held ws pp (24 * (ev.getD t default).1.length) ∧ EsAt d vp (ev.getD t default).2 ∧ Held ws vp (24 * (ev.getD t default).2.length) := by
  obtain ⟨zt, hz, hm⟩ := T.block
  have mv : ∀ {o v : Nat} {a : BitVec 64}, a = tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o → o + 8 ≤ 48 → UsizeAt d0 a v → ProverAsm.Runtime.WordAt d (tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) 8 v := fun {o v a} e ho h ↦ by
    have h := usize_word h
    rw [e] at h
    refine h.of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact hs _ hm _ (inRange_lt' (by simp only; omega))
  have e : ∀ x y, off (off tt (48 * t + x)) y = tt + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 (x + y) := fun x y ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
    exact off_add _ _ _
  obtain ⟨pp, ⟨⟨cp, a1, a2, a3, a4, a5, -⟩, a6⟩, a7⟩ := T.points t ht
  obtain ⟨vp, ⟨⟨cv, b1, b2, b3, b4, -⟩, b6⟩, b7⟩ := T.values t ht
  exact ⟨zt, pp, vp, hm, by omega, by omega, mv (e 0 8) (by decide) a2, mv (e 0 16) (by decide) a3, mv (e 24 8) (by decide) b2, mv (e 24 16) (by decide) b3,
    ProverAsm.Bus.X64.Sret.esAt_congr a6 (held_same a7 hs), a7, ProverAsm.Bus.X64.Sret.esAt_congr b6 (held_same b7 hs), b7⟩

/-- **The registers in the loop** over table `t`'s columns, at column `i`. -/
structure ColRegs (tt : BitVec 64) (t i : Nat) (m : MachineData) : Prop where
  r12 : reg m .r12 = BitVec.ofNat 64 (widthOf t)
  rbx : reg m .rbx = BitVec.ofNat 64 (baseOf t)
  rbp : reg m .rbp = BitVec.ofNat 64 i
  r14 : reg m .r14 = BitVec.ofNat 64 (24 * i)
  r15 : reg m .r15 = tt + BitVec.ofNat 64 (48 * t)

theorem table_nums : ∀ t < 6, 0 < widthOf t ∧ baseOf t + widthOf t ≤ 210 := fun t ht ↦ ⟨(widths.1 t ht).1, (widths.1 t ht).2.1⟩

section
variable [Host] {rt : Runtime} {S Sr Sf : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {ws P P' : List (BitVec 64 × Nat)} {k i j t n : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {d0 : DataMem} {tt cb To Ti q : BitVec 64} {cap : Nat} {cs : List ColumnClaim} {ev : List (List E × List E)}

/-- **The run is at directive `j`, in table `t`**, with the claims `cs` in the buffer `cb`; the blocks `P` have the copied points. -/
structure ColAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat) (k : Nat) (s0 : MachineState) (d0 : DataMem)
    (ws : List (BitVec 64 × Nat)) (cb : BitVec 64) (cap : Nat) (tt : BitVec 64) (t j : Nat) (P : List (BitVec 64 × Nat)) (cs : List ColumnClaim) (σ' : RtState) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 colL d0 j (P ++ (cb, 56 * cap) :: ws) ws σ' st
  claims : ClaimsIn (P ++ ws) st.data.dmem (fr m0 240) cb cap cs
  words : TabW st.data.dmem m0 tt t

local notation "ColAt'" => ColAt rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 ws cb cap tt

theorem ws_own {c x : BitVec 64 × Nat} (h : x ∈ P ++ ws) : x ∈ P ++ c :: ws := (List.mem_append.mp h).elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **After some code** that writes the ranges `L` of the frame, and new blocks. -/
theorem ColAt.step {L : List (Nat × Nat)} (h : ColAt' t i P cs σ' st) (hpc : st'.pc = Host.addrOf (k + j)) (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ'' lines' (P' ++ (cb, 56 * cap) :: ws) st'.data) (f : FrSame m0 L st.data.dmem st'.data.dmem)
    (hl : within L colL = true) (hc : keepOk L = true) (b : OwnSame (P ++ (cb, 56 * cap) :: ws) st.data.dmem st'.data.dmem) (hP : ∀ x ∈ P, x ∈ P') (hr : Reaches s0 st') : ColAt' t j P' cs σ'' st' := by
  refine ⟨⟨hpc, K, frSame_add h.here.frame f hl, h.here.same.trans (b.sub fun c hc ↦ ws_own (List.mem_append_right _ hc)), hr⟩, h.claims.keep (fun x hx ↦ ?_) (b.sub fun c hc ↦ ws_own hc) (fun i hi ↦ ?_) fun i hi ↦ ?_, h.words.keep f (keepOk_iff hc).1⟩
  · exact (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (hP x h)) fun h ↦ List.mem_append_right _ h
  · have := h.claims.le
    exact b _ (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by simp only; omega))
  · exact f.byte (keepOk_iff hc).2 (by decide) hi

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0) (hpl : Placed peCode k)
include H hpl

/-- A leaf of a walk that writes the frame only. -/
theorem ColAt.leaf (h : ColAt' t i P cs σ' st) {rs : List (BitVec 64 × Nat)} {E : Env} {conds : List (SBool × Bool)} {regs : List (Reg64 × Sym)} {words : List Write} {fl : List (Nat × Nat)} {v : List (RegMm × List Sym)}
    (G : Got S m0 rs E k (BusTables.here j conds regs words fl v) st.data.dmem s0 st') (K : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' (P ++ (cb, 56 * cap) :: ws) st'.data)
    (hl : within (frOf (BusTables.here j conds regs words fl v).lim) colL = true) (hc : keepOk (frOf (BusTables.here j conds regs words fl v).lim) = true) (hno : ((BusTables.here j conds regs words fl v).lim.all fun p ↦ Nat.beq p.1 0) = true) : ColAt' t j P cs σ' st' :=
  h.step G.pc K G.frame hl hc (Got.held H h.here.kept G hno) (fun _ h ↦ h) G.reach

/-- **The claim is written**: 5964 to 5922, `q` the copy of the point. -/
theorem col_push (ht : t < 6) (hi : i < widthOf t) (X : TabIn ws d0 tt ev) (h : ColAt' t 5964 P cs σ' st) (r : ColRegs tt t i st.data) (w1 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 192) 8 (ev.getD t default).1.length) (w2 : ProverAsm.Runtime.WordAt st.data.dmem (fr m0 144) 8 q.toNat)
    (hq : q ≠ 0 ∧ q.toNat % 8 = 0) (he : EsAt st.data.dmem q (ev.getD t default).1) (hh : Held (P ++ ws) q (24 * (ev.getD t default).1.length)) (hn : cs.length < cap)
    (cont : ∀ st', ColAt' t 5922 P (cs ++ [⟨baseOf t + i, (ev.getD t default).1, (ev.getD t default).2[i]'(by rw [X.width t ht]; exact hi)⟩]) σ' st' → ColRegs tt t i st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  obtain ⟨zt, pp, vp, hzm, hz, h63, -, -, x3, x4, -, -, x7, x8⟩ := X.at_ h.here.same ht
  have hzo : (tt, zt) ∈ P ++ (cb, 56 * cap) :: ws := ws_own (List.mem_append_right _ hzm)
  have tn := table_nums t ht
  have hiv : i < (ev.getD t default).2.length := by rw [X.width t ht]; exact hi
  -- the values' address
  refine go H hpl K okVals [tt + BitVec.ofNat 64 (48 * t), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), 0, 0, vp] 0 rfl rfl h.here.pc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K hzo).part (o := 48 * t) (k := 48) hz (by decide)) (List.pairwise_singleton _ _) (.inl rfl) h.here.reach ⟨r.r12, r.rbx, r.rbp, r.r14, reg_base r.r15 rfl, trivial⟩ ⟨x3, trivial⟩ rfl trivial trivial trivial
    ⟨trivial, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, trivial⟩
  have h1 := h.leaf H hpl G1 K1 rfl rfl rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ : reg s1.data .r12 = BitVec.ofNat 64 (widthOf t) ∧ reg s1.data .rbx = BitVec.ofNat 64 (baseOf t) ∧ reg s1.data .rbp = BitVec.ofNat 64 i ∧ reg s1.data .r14 = BitVec.ofNat 64 (24 * i) ∧ reg s1.data .rax = vp ∧
    reg s1.data .r15 = (Sym.ptr 1 0).eval _ ∧ True := G1.regs
  replace a6 := a6.trans (ptr0_eval _ _)
  have o1 : OwnSame (P ++ (cb, 56 * cap) :: ws) st.data.dmem s1.data.dmem := Got.held H K G1 rfl
  have f1 : FrSame m0 [] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  -- the value
  obtain ⟨⟨vb, zv⟩, hvm, rfl, hvz⟩ := x8.resolve_left (by omega)
  have hvo : (vb, zv) ∈ P ++ (cb, 56 * cap) :: ws := ws_own (List.mem_append_right _ hvm)
  have hvz : 24 * (ev.getD t default).2.length ≤ zv := hvz
  have b0 := es_item (ProverAsm.Bus.X64.Sret.esAt_congr x7 fun j hj ↦ o1 _ hvo _ (inRange_lt' (Nat.lt_of_lt_of_le hj hvz))) hiv
  obtain ⟨u, hu⟩ := limbs_at b0
  have len1 : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 256) 8 (BitVec.ofNat 64 cs.length).toNat := by
    have hl := h1.claims.len
    rw [show off (fr m0 240) 16 = fr m0 256 from (fr_add m0 240 16).symm] at hl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl.1]
    exact usize_word hl
  have cap1 : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 240) 8 (BitVec.ofNat 64 cap).toNat := by
    have hl := h1.claims.capW
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl.1]
    exact usize_word hl
  have hcap : cap < 2 ^ 64 := h1.claims.capW.1
  refine go H hpl K1 okValue [vb + BitVec.ofNat 64 (24 * i), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), BitVec.ofNat 64 cs.length, BitVec.ofNat 64 cap, vb, tt + BitVec.ofNat 64 (48 * t), 0, 0, u 0, u 1, u 2] 0 rfl rfl h1.here.pc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K1 hvo).part (o := 24 * i) (k := 24) (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) (.inl rfl) h1.here.reach ⟨a1, a2, a3, a4, a5, a6, trivial⟩
    ⟨len1, cap1, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide), trivial⟩ rfl trivial ⟨(ad_eval _ _ _).trans (BitVec.add_zero _).symm, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun s2 G2 K2 ↦ ?_, fun s2 G2 K2 ↦ ?_, trivial⟩
  swap
  · have := (isE_nat (x := cs.length) (y := cap) (not_eval G2.conds.1) rfl rfl (by omega) hcap).mp rfl
    omega
  have h2 := h1.leaf H hpl G2 K2 rfl rfl rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ : reg s2.data .r12 = BitVec.ofNat 64 (widthOf t) ∧ reg s2.data .rbx = BitVec.ofNat 64 (baseOf t) ∧ reg s2.data .rbp = BitVec.ofNat 64 i ∧ reg s2.data .r14 = BitVec.ofNat 64 (24 * i) ∧ reg s2.data .r15 = tt + BitVec.ofNat 64 (48 * t) ∧
    reg s2.data .r13 = BitVec.ofNat 64 cs.length ∧ True := G2.regs
  obtain ⟨v1, v2, v3, -⟩ : ProverAsm.Runtime.WordAt s2.data.dmem (fr m0 1344) 8 (u 0).toNat ∧ ProverAsm.Runtime.WordAt s2.data.dmem (fr m0 1352) 8 (u 1).toNat ∧ ProverAsm.Runtime.WordAt s2.data.dmem (fr m0 1360) 8 (u 2).toNat ∧ True := G2.words
  have o2 : OwnSame (P ++ (cb, 56 * cap) :: ws) st.data.dmem s2.data.dmem := o1.trans (Got.held H K1 G2 rfl)
  have f2 : FrSame m0 [(1344, 1368)] st.data.dmem s2.data.dmem := frSame_add (f1.mono rfl) G2.frame rfl
  -- the claim
  have hcm : (cb, 56 * cap) ∈ P ++ (cb, 56 * cap) :: ws := List.mem_append_right _ List.mem_cons_self
  obtain ⟨-, hcw, -, -, -, hcw2⟩ := own_live K2 hcm
  have hcw2 : cb.toNat + 56 * cap < 2 ^ 64 := hcw2
  obtain ⟨sw, sin⟩ := inRange_part (o := 56 * cs.length) (n := 56) hcw (by simp only; omega) (by decide)
  have esl : (cb + BitVec.ofNat 64 (56 * cs.length)).toNat = cb.toNat + 56 * cs.length := toNat_add_ofNat _ _ (by omega)
  have cb2 : ProverAsm.Runtime.WordAt s2.data.dmem (fr m0 248) 8 cb.toNat := by
    have := usize_word h2.claims.buf
    rwa [show off (fr m0 240) 8 = fr m0 248 from (fr_add m0 240 8).symm] at this
  have pn : (BitVec.ofNat 64 (ev.getD t default).1.length).toNat = (ev.getD t default).1.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine go H hpl K2 okWrite [cb + BitVec.ofNat 64 (56 * cs.length), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), tt + BitVec.ofNat 64 (48 * t), BitVec.ofNat 64 cs.length, cb, BitVec.ofNat 64 (ev.getD t default).1.length, q, 0, u 0, u 1, u 2]
    56 rfl rfl h2.here.pc (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K2 hcm).part (o := 56 * cs.length) (k := 56) (by simp only; omega) (by decide)) (List.pairwise_singleton _ _) (.inr ⟨_, rfl, le_rfl, fun q hq ↦ ⟨_, hcm, sin q hq⟩⟩) h2.here.reach
    ⟨b1, b2, b3, b4, b5, b6, trivial⟩ ⟨cb2, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [pn]; exact f2.word rfl (by decide) w1, f2.word rfl (by decide) w2, v1, v2, v3, trivial⟩ rfl trivial
    ⟨(ad_eval _ _ _).trans ((congrArg (cb + ·) ((ml_nat rfl).trans (by rw [Nat.mul_comm]))).trans (BitVec.add_zero _).symm), trivial⟩ trivial ⟨trivial, trivial⟩ rfl ⟨fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨c1, c2, c3, c4, c5, -⟩ : reg s3.data .r12 = BitVec.ofNat 64 (widthOf t) ∧ reg s3.data .rbx = BitVec.ofNat 64 (baseOf t) ∧ reg s3.data .rbp = BitVec.ofNat 64 i ∧ reg s3.data .r14 = BitVec.ofNat 64 (24 * i) ∧ reg s3.data .r15 = tt + BitVec.ofNat 64 (48 * t) ∧ True := G3.regs
  have e3 : (ad (.var 25) (.lit 1)).eval (cWrite.envAt k (ghosts m0 [cb + BitVec.ofNat 64 (56 * cs.length), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), tt + BitVec.ofNat 64 (48 * t), BitVec.ofNat 64 cs.length, cb, BitVec.ofNat 64 (ev.getD t default).1.length, q, 0, u 0, u 1, u 2]) s2.data) =
    BitVec.ofNat 64 (cs.length + 1) := ad_nat rfl rfl
  have e4 : (ad (.var 21) (.var 22)).eval (cWrite.envAt k (ghosts m0 [cb + BitVec.ofNat 64 (56 * cs.length), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), tt + BitVec.ofNat 64 (48 * t), BitVec.ofNat 64 cs.length, cb, BitVec.ofNat 64 (ev.getD t default).1.length, q, 0, u 0, u 1, u 2]) s2.data) =
    BitVec.ofNat 64 (baseOf t + i) := ad_nat rfl rfl
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, -⟩ := G3.words
  rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at y0
  rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at y4
  have len3 := fun (x : Nat) ↦ x
  have hnd : ∀ x ∈ P ++ ws, x ≠ (cb, 56 * cap) := fun x hx e ↦ by
    obtain ⟨-, n2, n3⟩ := List.nodup_append.mp (own_nodup K2)
    rcases List.mem_append.mp hx with hx | hx
    · exact n3 x hx _ List.mem_cons_self e
    · exact (List.nodup_cons.mp n2).1 (e ▸ hx)
  have offs : ∀ x, ¬ scratchRet m0 S x → ¬ InRange (cb + BitVec.ofNat 64 (56 * cs.length)) 56 x → s3.data.dmem.get? x = s2.data.dmem.get? x := fun x hx hn ↦ G3.off x hx fun p hp h1 b n hbn hin ↦ by
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨a, rfl, rfl⟩ | rfl
    · exact absurd h1 (by simp)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbn)
    exact hn ((inRange_iff sw).mpr ⟨by have h5 := hin.1; rwa [Nat.add_zero] at h5, hin.2⟩)
  have o3 : OwnSame (P ++ ws) s2.data.dmem s3.data.dmem := fun x hx y hy ↦ offs y (K2.own_stk H (ws_own hx) hy) fun hz ↦ hnd x hx (own_eq K2 (ws_own hx) hcm hy (sin y hz))
  have f3 : FrSame m0 [(256, 264)] s2.data.dmem s3.data.dmem := FrSame.mono G3.frame rfl
  have hbv : BytesAt s3.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 32) ((ev.getD t default).2[i]).toBytes := bytes_move b0 hu fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    exacts [y5, y6, y7]
  have esq : EsAt s3.data.dmem q (ev.getD t default).1 := ProverAsm.Bus.X64.Sret.esAt_congr he (held_same hh ((o2.sub fun _ hx ↦ ws_own hx).trans o3))
  have z1 : ProverAsm.Runtime.WordAt s3.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length)) 8 (ev.getD t default).1.length := by
    have y1 : ProverAsm.Runtime.WordAt s3.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (ev.getD t default).1.length).toNat := y1
    rwa [BitVec.add_zero, pn] at y1
  have z3 : ProverAsm.Runtime.WordAt s3.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 16) 8 (ev.getD t default).1.length := by
    have y3 : ProverAsm.Runtime.WordAt s3.data.dmem (cb + BitVec.ofNat 64 (56 * cs.length) + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 (ev.getD t default).1.length).toNat := y3
    rwa [pn] at y3
  have item := item_words (own := P ++ ws) z1 y2 z3 y4 hbv (by omega) hq h63 esq hh
  refine cont s3 ⟨⟨G3.pc, K3, frSame_add h2.here.frame G3.frame rfl, h2.here.same.trans (o3.sub fun c hc ↦ List.mem_append_right _ hc), G3.reach⟩, ?_, h2.words.keep f3 rfl⟩ ⟨c1, c2, c3, c4, c5⟩
  refine h2.claims.app (fun _ h ↦ h) o3 (fun j hj ↦ offs _ (K2.own_stk H hcm (inRange_lt' (by simp only; omega))) fun hz ↦ ?_) (f3.word rfl (by decide) (usize_word h2.claims.capW)) ?_ ?_ (by simp only [List.length_singleton]; omega) hcap h2.claims.ptr fun j hj ↦ ?_
  · have := (inRange_iff sw).mp hz
    rw [esl, toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [← fr_add]
    exact f3.word rfl (by decide) cb2
  · rw [← fr_add]
    exact y0
  · obtain rfl : j = 0 := by simpa using hj
    exact item

omit H hpl [Host] in
/-- The test for a virtual column. -/
theorem virt_nat [Kraken.Labels] {E : Env} {a b : Sym} {x y : Nat} {v : Bool} (h : (SBool.cmp .ult .W64 (ad (.lit 18446744073709551500) (ad a b)) (.lit 63)).eval E = v) (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y) (hx : x + y < 2 ^ 32) : isVirt (x + y) = v := by
  have h1 := ult_iff h
  rw [ad_nat (x := 18446744073709551500) rfl (ad_nat ha hb), show (Sym.lit 63).eval E = BitVec.ofNat 64 63 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  have h2 : isVirt (x + y) = true ↔ v = true := by
    rw [h1, isVirt, decide_eq_true_eq]
    omega
  cases v <;> cases h3 : isVirt (x + y) <;> simp_all

/-- **A column**: 5927 to 5922. -/
theorem col_step (U : OutUse rt S Sr Sf σ T pool wp tb cell sc blocks m0 To Ti) (ht : t < 6) (hi : i < widthOf t) (X : TabIn ws d0 tt ev) (h : ColAt' t 5927 P cs σ' st) (r : ColRegs tt t i st.data) (hn : cs.length < cap) (stop : ∀ st', Refused k s0 st' → R st')
    (cont : ∀ st' σ'' P', ColAt' t 5922 P' (cs ++ if isVirt (baseOf t + i) then [] else [⟨baseOf t + i, (ev.getD t default).1, (ev.getD t default).2[i]'(by rw [X.width t ht]; exact hi)⟩]) σ'' st' → ColRegs tt t i st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have K := h.here.kept
  obtain ⟨zt, pp, vp, hzm, hz, h63, x1, x2, x3, x4, x5, x6, -, -⟩ := X.at_ h.here.same ht
  have hzo : (tt, zt) ∈ P ++ (cb, 56 * cap) :: ws := ws_own (List.mem_append_right _ hzm)
  have tn := table_nums t ht
  have pn : (BitVec.ofNat 64 (ev.getD t default).1.length).toNat = (ev.getD t default).1.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have vn : (BitVec.ofNat 64 (ev.getD t default).2.length).toNat = (ev.getD t default).2.length := by rw [X.width t ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpw : pp.toNat + 24 * (ev.getD t default).1.length ≤ 2 ^ 64 := x5.1
  obtain ⟨hs, ha⟩ := block_got H K hzo malloc_sym (o := 48 * t) (n := 48) hz (by decide)
  refine go H hpl K okColHead [tt + BitVec.ofNat 64 (48 * t), gotAddr "malloc", BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), pp, BitVec.ofNat 64 (ev.getD t default).1.length, BitVec.ofNat 64 (ev.getD t default).2.length] 0 rfl rfl h.here.pc hs ha (.inl rfl) h.here.reach
    ⟨r.r12, r.rbx, r.rbp, r.r14, reg_base r.r15 rfl, trivial⟩ ⟨x1, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [pn]; exact x2, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [vn]; exact x4, got_word K malloc_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial
    ⟨trivial, trivial, trivial, rfl, trivial⟩ rfl ⟨fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, fun s1 G1 K1 ↦ ?_, trivial⟩
  · -- a virtual column
    have hv := virt_nat G1.conds.1 rfl rfl (by omega)
    have h1 := h.leaf H hpl G1 K1 rfl rfl rfl
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := G1.regs
    refine cont s1 σ' P ?_ ⟨a1, a2, a3, a4, a5.trans (ptr0_eval _ _)⟩
    rw [hv, ite_eq_left rfl, List.append_nil]
    exact h1
  · -- no value: the table has one for each column
    have := (ult_nat (x := i) (y := (ev.getD t default).2.length) (not_eval G1.conds.1) rfl rfl (by omega) (by rw [X.width t ht]; omega)).not.mp (by decide)
    rw [X.width t ht] at this
    omega
  · -- no coordinate
    have hv := virt_nat G1.conds.2.2.1 rfl rfl (by omega)
    have h0 : (ev.getD t default).1.length = 0 := by
      have : BitVec.ofNat 64 (ev.getD t default).1.length = 0 := (isZ_iff G1.conds.1).mp rfl
      rw [← pn, this]; rfl
    have h1 := h.leaf H hpl G1 K1 rfl rfl rfl
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := G1.regs
    have w1 : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 192) 8 (BitVec.ofNat 64 (ev.getD t default).1.length).toNat := G1.words.1
    rw [pn] at w1
    refine col_push H hpl ht hi X h1 ⟨a1, a2, a3, a4, a5.trans (ptr0_eval _ _)⟩ w1 (q := 8) G1.words.2.1 ⟨by decide, by decide⟩ ?_ (.inl (by rw [h0])) hn fun s2 h2 r2 ↦ cont s2 σ' P ?_ r2
    · rw [List.length_eq_zero_iff.mp h0]
      exact ⟨show (8 : BitVec 64).toNat + 24 * 0 ≤ 2 ^ 64 by decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · rw [hv]; exact h2
  -- the copy of the point
  have hv := virt_nat G1.conds.2.1 rfl rfl (by omega)
  have h0 : (ev.getD t default).1.length ≠ 0 := fun e ↦ absurd ((isZ_iff G1.conds.1).mpr (show BitVec.ofNat 64 (ev.getD t default).1.length = 0 by rw [e]; rfl)) (by decide)
  obtain ⟨n, hnl⟩ : ∃ n, (ev.getD t default).1.length = n := ⟨_, rfl⟩
  rw [hnl] at h0 hpw pn x6
  have eb : (by24 (.var 25)).eval (cColHead.envAt k (ghosts m0 [tt + BitVec.ofNat 64 (48 * t), gotAddr "malloc", BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), pp, BitVec.ofNat 64 (ev.getD t default).1.length, BitVec.ofNat 64 (ev.getD t default).2.length]) st.data) =
    BitVec.ofNat 64 (24 * n) := by24_eval (by rw [← hnl]; rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := G1.regs
  replace a1 : reg s1.data .r15 = BitVec.ofNat 64 (widthOf t) := a1
  replace a2 : reg s1.data .rbx = tt + BitVec.ofNat 64 (48 * t) := a2.trans (ptr0_eval _ _)
  replace a3 : reg s1.data .rbp = BitVec.ofNat 64 i := a3
  replace a4 : reg s1.data .r14 = BitVec.ofNat 64 (24 * i) := a4
  replace a5 : reg s1.data .r13 = pp := a5
  replace a6 : reg s1.data .r12 = BitVec.ofNat 64 (24 * n) := a6.trans eb
  replace a7 : reg s1.data .rdi = BitVec.ofNat 64 (24 * n) := a7.trans eb
  have w1 : ProverAsm.Runtime.WordAt s1.data.dmem (fr m0 192) 8 (BitVec.ofNat 64 (ev.getD t default).1.length).toNat := G1.words.1
  rw [hnl, pn] at w1
  have f1 : FrSame m0 [(192, 200)] st.data.dmem s1.data.dmem := FrSame.mono G1.frame rfl
  have o1 : OwnSame (P ++ (cb, 56 * cap) :: ws) st.data.dmem s1.data.dmem := Got.held H K G1 rfl
  refine malloc_step H U.malloc U.deep K1 G1.pc.1 (n := 24 * n) (by rw [a7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) G1.reach fun s2 σ2 own2 hown K2 A2 ↦ ?_
  have pc2 : s2.pc = Host.addrOf (k + 5944) := A2.pc.trans G1.pc.2
  have walk : ∀ {s : MachineState}, Reaches s s2 → _ := fun {s} (hre : Reaches s s2) ↦ go H hpl (s0 := s) (R := R) K2 okPtBuf [reg s2.data .rax, 0, BitVec.ofNat 64 (widthOf t), tt + BitVec.ofNat 64 (48 * t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), pp, BitVec.ofNat 64 (24 * n)] 0 rfl rfl pc2
    (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) hre ⟨(A2.regs .r15 rfl).trans a1, (A2.regs .rbx rfl).trans a2, (A2.regs .rbp rfl).trans a3, (A2.regs .r14 rfl).trans a4, rfl, (A2.regs .r13 rfl).trans a5, (A2.regs .r12 rfl).trans a6, trivial⟩ trivial rfl trivial trivial trivial ⟨rfl, trivial, trivial⟩ rfl
  by_cases hzr : reg s2.data .rax = 0
  · refine walk (.refl _) ⟨fun s3 G3 K3 ↦ ?_, fun s3 G3 K3 ↦ ?_, trivial⟩
    · exact .done _ (stop s3 (refused_malloc (i := 5943) (malloc_calls 5943 (by simp)) G3.pc.1 G3.regs.1 (G1.pc.2 ▸ A2.answered (· = 0) hzr s3 G3.reach)))
    · exact absurd ((isZ_iff G3.conds.1).mpr hzr) (by decide)
  refine walk A2.reach ⟨fun s3 G3 K3 ↦ absurd ((isZ_iff G3.conds.1).mp rfl) hzr, fun s3 G3 K3 ↦ ?_, trivial⟩
  obtain ⟨-, hal, rfl⟩ := hown.resolve_left fun hx ↦ hzr hx.1
  have h8 : (reg s2.data .rax).toNat % 8 = 0 := hal 3 (by decide) (by omega)
  set q := reg s2.data .rax with hq
  have h2 : ColAt' t 5944 ((q, 24 * n) :: P) cs σ2 s2 := h.step pc2 K2 (frSame_add f1 A2.frame rfl) rfl rfl (o1.trans A2.blocks) (fun _ hx ↦ List.mem_cons_of_mem _ hx) A2.reach
  have h3 := h2.leaf H hpl G3 K3 rfl rfl rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ : reg s3.data .r15 = BitVec.ofNat 64 (widthOf t) ∧ reg s3.data .rbx = tt + BitVec.ofNat 64 (48 * t) ∧ reg s3.data .rbp = BitVec.ofNat 64 i ∧ reg s3.data .r14 = BitVec.ofNat 64 (24 * i) ∧ reg s3.data .rax = q ∧ reg s3.data .r13 = pp ∧
    reg s3.data .r12 = BitVec.ofNat 64 (24 * n) ∧ True := G3.regs
  have w3 : ProverAsm.Runtime.WordAt s3.data.dmem (fr m0 192) 8 n := (frSame_add (L := []) A2.frame G3.frame (by rfl)).word rfl (by decide) w1
  obtain ⟨hs, ha⟩ := got_only H K3 sym_memcpy
  refine go H hpl K3 okPtCopy [q, gotAddr "memcpy", BitVec.ofNat 64 (widthOf t), tt + BitVec.ofNat 64 (48 * t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), pp, BitVec.ofNat 64 (24 * n)] 0 rfl rfl h3.here.pc hs ha (.inl rfl) h3.here.reach ⟨b1, b2, b3, b4, b5, b6, b7, trivial⟩ ⟨LateClaims.got_word K3 sym_memcpy, trivial⟩ rfl
    ⟨rfl, trivial⟩ trivial trivial ⟨rfl, trivial⟩ rfl ⟨fun s4 G4 K4 ↦ ?_, trivial⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ : reg s4.data .r15 = BitVec.ofNat 64 (widthOf t) ∧ reg s4.data .rbx = tt + BitVec.ofNat 64 (48 * t) ∧ reg s4.data .rbp = BitVec.ofNat 64 i ∧ reg s4.data .r14 = BitVec.ofNat 64 (24 * i) ∧ reg s4.data .rdi = q ∧ reg s4.data .rsi = pp ∧
    reg s4.data .rdx = BitVec.ofNat 64 (24 * n) ∧ True := G4.regs
  have w4 : ProverAsm.Runtime.WordAt s4.data.dmem (fr m0 144) 8 q.toNat := G4.words.1
  have o4 : OwnSame ((q, 24 * n) :: P ++ (cb, 56 * cap) :: ws) s3.data.dmem s4.data.dmem := Got.held H K3 G4 rfl
  obtain ⟨⟨b', zb⟩, hbm, rfl, hle⟩ := x6.resolve_left (by omega)
  have hle : 24 * n ≤ zb := hle
  have hbo : (b', zb) ∈ (q, 24 * n) :: (P ++ (cb, 56 * cap) :: ws) := List.mem_cons_of_mem _ (ws_own (List.mem_append_right _ hbm))
  have hnq := (List.nodup_cons.mp (own_nodup K2)).1
  have hne : (q, 24 * n) ≠ (b', zb) := fun e ↦ hnq (e ▸ ws_own (List.mem_append_right _ hbm))
  refine copy_step H U.memcpy U.deep K4 G4.pc.1 G4.reach (b := (q, 24 * n)) (b' := (b', zb)) List.mem_cons_self hbo hne (o := 0) (n := 24 * n) (by omega) (by simp) hle (c5.trans (BitVec.add_zero _).symm) c6 (by rw [c7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) fun s5 K5 A5 hby _ ↦ ?_
  have mb := (own_live K4 hbo).1
  have hg := copied_get (fun i hi ↦ mb i (Nat.lt_of_lt_of_le hi hle)) hby
  -- the claims and the other blocks are as they were
  have o5 : OwnSame (P ++ (cb, 56 * cap) :: ws) s3.data.dmem s5.data.dmem := (o4.sub fun c hc ↦ List.mem_cons_of_mem _ hc).trans (A5.blocks.sub fun c hc ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hc, by simpa using fun e : c = (q, 24 * n) ↦ hnq (e ▸ hc)⟩)
  have h5 : ColAt' t 5951 ((q, 24 * n) :: P) cs σ2 s5 := by
    have f5 : FrSame m0 [(144, 152)] s3.data.dmem s5.data.dmem := frSame_add (FrSame.mono G4.frame rfl) A5.frame rfl
    refine ⟨⟨A5.pc.trans G4.pc.2, K5, frSame_add h3.here.frame f5 rfl, h3.here.same.trans (o5.sub fun c hc ↦ ws_own (List.mem_append_right _ hc)), A5.reach⟩, ?_, h3.words.keep f5 rfl⟩
    -- the claims' points are in the older blocks
    have hc3 : ClaimsIn (P ++ ws) s3.data.dmem (fr m0 240) cb cap cs := h.claims.keep (fun _ h ↦ h) (((o1.trans A2.blocks).trans ((Got.held H K2 G3 rfl).sub fun _ hx ↦ List.mem_cons_of_mem _ hx)).sub fun _ hx ↦ ws_own hx) (fun j hj ↦ ?_) fun j hj ↦ ?_
    · refine hc3.keep (fun _ hx ↦ List.mem_cons_of_mem _ hx) (o5.sub fun _ hx ↦ ws_own hx) (fun j hj ↦ ?_) fun j hj ↦ f5.byte rfl (by decide) hj
      have := h.claims.le
      exact o5 _ (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by simp only; omega))
    · have := h.claims.le
      exact ((o1.trans A2.blocks).trans ((Got.held H K2 G3 rfl).sub fun _ hx ↦ List.mem_cons_of_mem _ hx)) _ (List.mem_append_right _ List.mem_cons_self) _ (inRange_lt' (by simp only; omega))
    · exact (frSame_add (frSame_add f1 A2.frame rfl) G3.frame (by rfl)).byte rfl (by decide) hj
  obtain ⟨zt', -, -, hzm', hz', -, -, -, -, y4, -⟩ := X.at_ h5.here.same ht
  refine go H hpl K5 okCopied [tt + BitVec.ofNat 64 (48 * t), 0, BitVec.ofNat 64 (widthOf t), BitVec.ofNat 64 (baseOf t), BitVec.ofNat 64 i, BitVec.ofNat 64 (24 * i), 0, 0, BitVec.ofNat 64 (ev.getD t default).2.length] 0 rfl rfl h5.here.pc
    (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact (own_seen H K5 (List.mem_cons_of_mem _ hzo)).part (o := 48 * t) (k := 48) hz (by decide)) (List.pairwise_singleton _ _) (.inl rfl) h5.here.reach
    ⟨(A5.regs .r15 rfl).trans c1, reg_base ((A5.regs .rbx rfl).trans c2) rfl, (A5.regs .rbp rfl).trans c3, (A5.regs .r14 rfl).trans c4, trivial⟩
    ⟨by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show baseOf t < 2 ^ 64 by omega)]; exact h5.words.w112, by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat; rw [vn]; exact y4, trivial⟩ rfl trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ rfl ⟨fun s6 G6 K6 ↦ ?_, fun s6 G6 K6 ↦ ?_, trivial⟩
  swap
  · have := (ult_nat (x := i) (y := (ev.getD t default).2.length) G6.conds.1 rfl rfl (by omega) (by rw [X.width t ht]; omega)).not.mp (by decide)
    rw [X.width t ht] at this
    omega
  have h6 := h5.leaf H hpl G6 K6 rfl rfl rfl
  obtain ⟨d1, d2, d3, d4, d5, -⟩ := G6.regs
  have f46 : FrSame m0 [] s4.data.dmem s6.data.dmem := frSame_add A5.frame G6.frame (by rfl)
  have w6 : ProverAsm.Runtime.WordAt s6.data.dmem (fr m0 192) 8 (ev.getD t default).1.length := by
    rw [hnl]
    exact f46.word rfl (by decide) ((FrSame.mono (L' := [(144, 152)]) G4.frame rfl).word rfl (by decide) w3)
  have o6 : OwnSame ((q, 24 * n) :: P ++ (cb, 56 * cap) :: ws) s5.data.dmem s6.data.dmem := Got.held H K5 G6 rfl
  refine col_push H hpl ht hi X h6 ⟨d1, d2, d3, d4, d5.trans (ptr0_eval _ _)⟩ w6 (f46.word rfl (by decide) w4) ⟨hzr, h8⟩ ?_ (.inr ⟨(q, 24 * n), List.mem_cons_self, rfl, by rw [hnl]⟩) hn fun s7 h7 r7 ↦ cont s7 σ2 ((q, 24 * n) :: P) ?_ r7
  · refine esAt_moved x5 (by rw [hnl]; exact (own_live K2 List.mem_cons_self).2.1) fun j hj ↦ ?_
    rw [hnl] at hj
    have e4 := hg j hj
    rw [BitVec.add_zero] at e4
    refine (o6 _ List.mem_cons_self _ (inRange_lt' hj)).trans (e4.trans ((o4 _ hbo _ (inRange_lt' (Nat.lt_of_lt_of_le hj hle))).trans ?_))
    exact ((o1.trans A2.blocks).trans ((Got.held H K2 G3 rfl).sub fun _ hx ↦ List.mem_cons_of_mem _ hx)) _ (ws_own (List.mem_append_right _ hbm)) _ (inRange_lt' (Nat.lt_of_lt_of_le hj hle))
  · rw [hv]; exact h7

end

#guard_axioms col_push
#guard_axioms col_step

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
