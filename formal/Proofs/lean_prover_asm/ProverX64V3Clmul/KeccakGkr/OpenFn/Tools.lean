module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Heavy

/-!
# What the stretches of `open` share (x86-64)

- `walkOk`, `libS`: a walk's check, and the state before a call through a GOT slot;
- `FWs.pick`, `Ke.cover`, `Went.andThen`, ...: what a stretch keeps, in the form that the next one takes;
- `AtCall.freeMid`, `free_vec`: a block of the run is freed;
- `AtCall.rustAlloc`: `__rust_alloc`, with the block's alignment; `AtCall.addScalarIn`: an element of a block is sent;
- `esF_of`, `esAt_of`: the elements as the cuts state them, and one by one.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (inRange_first live_disj)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- A walk's check. -/
def walkOk (cuts : List Nat) (i : Nat) (S : SState) (dead : List (SBool × Bool)) (Ts : List To) : Bool :=
  match run openCode jumpTargets cuts i S with
  | some lv => lv.all fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)
  | none => false

/-- Before a call of `f` through its GOT slot, which is region `1`; the walk knows the words `ws` and the registers `kn`. -/
def libS (f : Label) (ws : List Write := []) (kn : List (Reg64 × Sym) := []) : SState :=
  vS [8] [1] ((.rsp, .ptr 0 16) :: kn) (⟨1, 0, 8, .label f⟩ :: ws) [] [(.label (f ++ "@GOTPCREL"), 1, 0)]

/-- The word at the frame's offset `o` is the variable `i`. -/
def fwV (o i : Nat) : Write := ⟨0, o, 8, .var i⟩

/-- To `free` of the variable `1`, which returns to `n`. -/
def toFree (n : Nat) (rs : List (Reg64 × Sym)) : To where
  stop := .call "free" n
  rsp := 8
  regs := rs ++ [(.rdi, .var 1)]

/-- The variable `0` is `0`. -/
def zero0 : List (SBool × Bool) := [(.cmp .eq .W64 (.var 0) (.lit 0), true)]

end

public section

theorem walkOk.ex {cuts : List Nat} {i : Nat} {S : SState} {dead : List (SBool × Bool)} {Ts : List To} (h : walkOk cuts i S dead Ts = true) :
    ∃ lv, run openCode jumpTargets cuts i S = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true := by
  unfold walkOk at h
  split at h
  · next lv e => exact ⟨lv, e, h⟩
  · cases h

/-- Some words of a list, by their places. -/
theorem FWs.pick {c : OCall} {d : DataMem} {ws ws' : List (Nat × BitVec 64)} (h : FWs c d ws) (is : List Nat) (e : is.map (fun i ↦ ws[i]?) = ws'.map some) : FWs c d ws' := fun p hp ↦ by
  have hm := List.mem_map_of_mem (f := some) hp
  rw [← e] at hm
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hm
  exact h p (List.mem_of_getElem? hi)

theorem apart_ne {b b' : Region} (h : Apart b.1 b.2 b'.1 b'.2) (h0 : 0 < b.2) : b ≠ b' := by
  rintro rfl
  unfold Apart at h
  omega

/-- An element at another place. -/
theorem eAt_move {d d' : DataMem} {a a' : BitVec 64} {x : E} (h : EAt d a x) (e : ∀ t < 24, d'.get? (a' + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : EAt d' a' x := by
  have key : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt d (a + BitVec.ofNat 64 o) 8 v → WordAt d' (a' + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ by
    have A : Arr 8 d (a + BitVec.ofNat 64 o) 1 fun _ ↦ v := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      simpa using hw
    have := (A.move (p' := a' + BitVec.ofNat 64 o) fun j hj ↦ by rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact e _ (by omega)) 0 (by decide)
    simpa using this
  obtain ⟨h0, h1, h2⟩ := h.at3
  exact eAt_of3 (key (by decide) h0) (key (by decide) h1) (key (by decide) h2)

/-- Elements at another place. -/
theorem EsF.move {d d' : DataMem} {p p' : BitVec 64} {n : Nat} {f : Nat → E} (h : EsF d p n f) (ha : ∀ j < 24 * n, d'.get? (p' + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : EsF d' p' n f := fun i hi ↦
  eAt_move (h i hi) fun t ht ↦ by
    rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
    exact ha _ (by omega)

theorem EsF.congr {d : DataMem} {p : BitVec 64} {n : Nat} {f g : Nat → E} (h : EsF d p n f) (e : ∀ i < n, f i = g i) : EsF d p n g := fun i hi ↦ e i hi ▸ h i hi

/-- **The elements of a list, one by one.** -/
theorem esF_of {d : DataMem} {a : BitVec 64} {xs : List E} (h : ProverAsm.Statement.Bus.EsAt d a xs) : EsF d a xs.length fun i ↦ xs.getD i 0 := fun i hi ↦ by
  have := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.esAt_get h hi
  show EAt d _ (xs.getD i 0)
  rw [show xs.getD i 0 = xs[i] from by simp [List.getD_eq_getElem?_getD, hi]]
  exact Mle.MleEval.eAt_of_bytes (by simpa using this.1) (by simpa using this.2)

/-- **A list of elements, from its elements.** -/
theorem esAt_of {d : DataMem} {a : BitVec 64} {xs : List E} {n : Nat} (hn : xs.length = n) (hw : NoWrap a (24 * n)) (h : EsF d a n fun i ↦ xs.getD i 0) : ProverAsm.Statement.Bus.EsAt d a xs := by
  subst hn
  refine ⟨hw, fun j hj ↦ ?_⟩
  have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length xs
  rw [hl] at hj
  have hi : j / 24 < xs.length := by omega
  have ht : j % 24 < 24 := Nat.mod_lt _ (by decide)
  have hw1 : NoWrap (a + BitVec.ofNat 64 (24 * (j / 24))) 24 := by
    unfold NoWrap at hw ⊢
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have := Mle.MleEval.bytes_of_eAt hw1 (h _ hi) (j % 24) ht
  rw [Prove.add_add_ofNat, show 24 * (j / 24) + j % 24 = j from Nat.div_add_mod j 24] at this
  rw [this]
  have e := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem xs hi ht
  simp only [Nat.div_add_mod] at e
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact congrArg some e.symm

section
variable [Host] {k S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc σ' : RtState} {st st' s : MachineState}

omit [Host] in
/-- A copied byte. -/
theorem copy_get {d d0 : DataMem} {a b : BitVec 64} {n : Nat} (h : BytesAt d a (NativeRustcX64.bytesOf d0 b n)) (hs : Mapped d0 b n) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = d0.get? (b + BitVec.ofNat 64 i) := by
  rw [h i (by simpa [NativeRustcX64.bytesOf] using hi)]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hs i hi)
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hy, Option.getD_some]

omit [Host] in
/-- Wider ranges of the frame. -/
theorem Ke.cover [Kraken.Labels] {rs : List Reg64} {dr dr' : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) (hl : (0, 16) ∈ dr')
    (hd : ∀ ab ∈ dr, ∃ ab' ∈ dr', ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2) : Ke c rs dr' G D σ0 σ1 s0 s1 :=
  ⟨h.regs, let L := h.lst
    ⟨L.fr, L.off, L.rsp, L.df, L.stk, L.rt, L.keep, hl, fun j hj ho ↦ L.frame j hj fun ab hab hj' ↦ by
      obtain ⟨ab', h1, h2, h3⟩ := hd ab hab
      exact ho ab' h1 ⟨Nat.le_trans h2 hj'.1, Nat.lt_of_lt_of_le hj'.2 h3⟩, L.hole⟩⟩

/-- No step is a stretch. -/
theorem Ke.start {i : Nat} (he : OEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) (rs : List Reg64) {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (h : (0, 16) ∈ dr) :
    Ke c rs dr (fun _ ↦ False) D σc σc st st :=
  ((Ke.refl he H rs).cover h fun _ hab ↦ ⟨(0, 16), h, List.mem_singleton.mp hab ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim


omit [Host] in
/-- A part of the frame is not the caller's. -/
theorem Ke.dropFr [Kraken.Labels] (he : OEntry c) {rs : List Reg64} {dr : List (Nat × Nat)} {G : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} {o n : Nat} (ho : o + n ≤ 840)
    (h : Ke c rs dr G (InRange (c.l + BitVec.ofNat 64 o) n) σ0 σ1 s0 s1) : Ke c rs dr G (fun _ ↦ False) σ0 σ1 s0 s1 :=
  ⟨h.regs, h.lst.sub fun _ hq ↦ ⟨hq.1, hq.2.1, fun h ↦ hq.1.2.2 (he.frameOk.1.frame_stk (inRange_sub h ho))⟩⟩

omit [Host] in
theorem Kp.ke [Kraken.Labels] {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Kp c σ0 dr G D σ1 s0 s1) (rs : List Reg64) (hr : (rs.all calleeSaved) = true := by rfl) : Ke c rs dr G D σ0 σ1 s0 s1 :=
  ⟨fun r h' ↦ h.regs r (List.all_eq_true.mp hr r h'), h.lst⟩


/-- **What a walk to a call and the call keep.** -/
theorem Went.andThen {env : Env} {T : To} {st2 : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (hp : T.hp = []) {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs)
    (h' : Ke c rs dr G D σc σ' st' st2) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs ((0, 16) :: T.fr ++ dr) G D σc σ' st st2 := by
  refine ⟨fun r hr ↦ (h'.regs r hr).trans ((W.regs _ (h r hr)).trans (e r)), ?_⟩
  refine LSt.trans (W.lst.sub fun q hq ↦ ⟨hq.1, id, heap0 hp⟩) (h'.lst.sub fun q hq ↦ ?_)
  have h1 := W.lst.keep q ⟨hq.1, id, heap0 hp⟩
  exact ⟨⟨h1.2.1, h1.2.2, hq.1.2.2⟩, hq.2.1, hq.2.2⟩

/-- What a walk keeps, in wider ranges of the frame. -/
theorem Went.kc {env : Env} {T : To} (W : Went k c lines bl sp' pf' pv σc env T st st') {rs : List Reg64} {dr : List (Nat × Nat)} {D : BitVec 64 → Prop} (hr : T.rsp = 16) (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs) (hl : (0, 16) ∈ dr)
    (hf : ∀ ab ∈ T.fr, ∃ ab' ∈ dr, ab'.1 ≤ ab.1 ∧ ab.2 ≤ ab'.2) (hD : ∀ q, T.Heap env q → D q) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs dr (fun _ ↦ False) D σc σc st st' :=
  ((W.ke hr h e).cover hl fun ab hab ↦ (List.mem_cons.mp hab).elim (fun h ↦ ⟨_, hl, h ▸ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩) (hf ab)).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) hD

/-! ## The blocks -/

/-- **A call of `free`** on a block in the middle. -/
theorem AtCall.freeMid {R : MachineState → Prop} (L : Lib c S) (he : OEntry c) {j : Nat} {l1 l2 : List Region} {b : Region} (h0 : Reaches s st) (H : AtCall k c lines (l1 ++ b :: l2) sp' pf' pv σc "free" j st) (hdi : reg st.data .rdi = b.1)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp' pf' pv σ' j st' → Kp c σc [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σ' st st' → BlSame (l1 ++ l2) st.data.dmem st'.data.dmem → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hb : b ∈ l1 ++ b :: l2 := List.mem_append_right _ (List.mem_cons_self ..)
  have h0b := (H.run.blocks b hb).2.1
  have hp := List.pairwise_append.mp H.run.blApart
  refine H.free L he h0 hdi hb (bl' := l1 ++ l2) ((List.sublist_cons_self ..).append_left _) (fun h ↦ ?_) fun st' σ' h1 h2 h3 _ ↦ cont st' σ' h1 h2 h3
  rcases List.mem_append.mp h with h | h
  · exact apart_ne (b := b) (b' := b) (hp.2.2 b h b (List.mem_cons_self ..)) h0b rfl
  · exact apart_ne (b := b) (b' := b) ((List.pairwise_cons.mp hp.2.1).1 b h) h0b rfl

/-- **One `Vec` is freed**: its capacity at the frame's offset `o`, its block `b` at `p`. -/
theorem free_vec (hp : Placed openCode k) (L : Lib c S) (he : OEntry c) {i n o p : Nat} {rs : List Reg64} {cuts : List Nat} (hw : walkOk cuts i (libS "free" [fwV o 0, fwV p 1]) zero0 [toFree n (same rs)] = true)
    {l1 l2 : List Region} {b : Region} (H : AtL k c lines (l1 ++ b :: l2) sp' pf' pv σc i st) {x0 : BitVec 64} (h0 : x0 ≠ 0) (f : FWs c st.data.dmem [(o, x0), (p, b.1)]) (hrs : (rs.all calleeSaved) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', AtL k c lines (l1 ++ l2) sp' pf' pv σ' n st' ∧ Ke c rs [(0, 16)] (InRange b.1 b.2) (fun _ ↦ False) σc σ' st st' ∧ BlSame (l1 ++ l2) st.data.dmem st'.data.dmem) st := by
  have g := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (vals [x0, b.1]) (Host.addrOf (k + n)).toBitVec (known := []) (walkOk.ex hw) ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, f.get 0 rfl, f.get 1 rfl, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩
    ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_var, env_var, ev_lit]
    intro h
    exact h0 (by simpa [CmpOp.apply, low, vals] using h)
  have H1 := W1.call he H (ours0 rfl) (l := "free") (j := n) rfl rfl
  have B1 := W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  refine H1.freeMid L he W1.reach (W1.reg (v := .var 1) (by simp [toFree]) rfl) fun st2 σ2 H2 K2 B2 ↦ .done _ ⟨σ2, H2, (W1.andThen rfl (fun r h ↦ List.mem_append_left _ (List.mem_map_of_mem h)) (K2.ke rs hrs)).cover (by simp) fun ab h ↦ ⟨(0, 16), by simp, by
    obtain rfl : ab = (0, 16) := by simpa [toFree] using h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩, (B1.sub fun x h ↦ ?_).trans B2⟩
  exact (List.mem_append.mp h).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-! ## `__rust_alloc` -/

/-- **A call of `__rust_alloc`** of `n` bytes, aligned to `al`: its block, or the piece ends; `ref` runs the code after a refusal. -/
theorem AtCall.rustAllocR {A : MachineState → Prop} {Sr i : Nat} (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc rustAllocLabel (i + 1) st) {n al : Nat}
    (hn : (reg st.data .rdi).toNat = n) (hal : (reg st.data .rsi).toNat = al) (hpw : PowTwo al) (hpos : 0 < n) (hi : (i, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length)
    (ref : ∀ st' σ', AtL k c lines bl sp' pf' pv σ' (i + 1) st' → reg st'.data .rax = 0 → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) (fun st2 ↦ ProverAsm.Contract.Prove.Cut.RefusedExit st2 ∧ Reaches st' st2) st')
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % al = 0 → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  obtain ⟨hpre, hcr, -⟩ := H.run.callPre he H.rsp H.df hSr
  refine (eventually_reaches (Spec.apply (hra σc) H.pc ⟨hpre, by omega, by rw [hal]; exact hpw, hcr⟩)).bind fun st' ⟨⟨h1, h2, ⟨⟨σ', hpost, ha, hh⟩, h4⟩⟩, hre⟩ ↦ ?_
  have hs := Skip.saved_own hpost
  obtain ⟨a1, a2, a3⟩ := H.run.alloc he H.rsp H.df hSr (Skip.Frame.of_post hpost hh) h2 h4 (List.mem_singleton_self _) fun q hq ↦ .inl hq
  have h3' : LSt c.dc 16 (KeepBut c σc st.data.dmem (fun _ ↦ False) fun _ ↦ False) [(0, 16)] st.data σ' st'.data := a1.sub fun q hq ↦ hq.1
  have hr : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r := fun r hr ↦ hs.1 r hr
  rw [hn, hal] at ha
  rcases ha with ⟨e0, hl⟩ | ⟨hne, hH, hal', hl⟩
  · have H' := H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) (a2 hl)
    exact (ref st' σ' H' e0 hr).mono fun st2 ⟨g1, g2⟩ ↦ .inr (.inl (stop_lib (mem_libs hi rfl) h0 H.pc H.ret hre h1 h2 e0 g2 g1))
  · obtain ⟨b1, b2, -⟩ := a3 _ _ hne hH hl
    exact cont st' σ' (H.back he h1 h3' (fun q hq ↦ hq.elim False.elim False.elim) b2) hne hal' ⟨hr, h3'⟩ ((⟨hr, h3'⟩ : Kp ..).bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)

/-- **A call of `__rust_alloc`** of `n` bytes, aligned to `al`: its block, or the piece ends. -/
theorem AtCall.rustAlloc {A : MachineState → Prop} {Sr i : Nat} (hra : RustAllocSpec c.rt Sr) (hSr : Fits c Sr) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc rustAllocLabel (i + 1) st) {n al : Nat}
    (hn : (reg st.data .rdi).toNat = n) (hal : (reg st.data .rsi).toNat = al) (hpw : PowTwo al) (hpos : 0 < n) (hi : (i, some rustAllocLabel) ∈ callsIn openCode 0 openCode.length) {cuts : List Nat} {e v : Nat} (hv : (BitVec.ofNat 64 v) ≠ 0)
    {kn : List (Reg64 × Sym)} (hkn : ∀ st' : MachineState, (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → AllOf (fun p ↦ reg st'.data p.1 = p.2.eval (VEnv st'.data c.dc [] [] (fun _ ↦ 0) (Host.addrOf (k + e)).toBitVec)) kn)
    (hw : walkOk cuts (i + 1) (vS [] [] ((.rsp, .ptr 0 16) :: (.rax, .lit 0) :: kn) []) [] [toErr e v] = true)
    (cont : ∀ st' σ', AtL k c lines ((reg st'.data .rax, n) :: bl) sp' pf' pv σ' (i + 1) st' → reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % al = 0 → Kp c σc [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st :=
  H.rustAllocR hra hSr he h0 hn hal hpw hpos hi (fun st' σ' H' e0 hr ↦ H'.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + e)).toBitVec (known := (.rax, .lit 0) :: kn) (walkOk.ex hw) trivial trivial (ap_ro (by simp)) ⟨e0, hkn st' hr⟩ trivial trivial trivial
    trivial ⟨rfl, trivial⟩ ⟨(fun q h ↦ absurd h.choose_spec.1 List.not_mem_nil), trivial⟩ ⟨fun st2 W _ ↦ .done _ ⟨.inl ⟨W.stop.1, by rw [W.regs (.rdi, .lit v) (List.mem_singleton_self _)]; exact hv⟩, W.reach⟩, trivial⟩) cont

/-! ## An element of a block is sent -/

omit [Host] in
theorem apart_in [Kraken.Labels] {a p : BitVec 64} {n m u l : Nat} (h : Apart a n p m) (hw : NoWrap a n) (hu : u + l ≤ n) (hl : 0 < l) : Apart (a + BitVec.ofNat 64 u) l p m := by
  unfold NoWrap at hw
  unfold Apart at h ⊢
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- The precondition of a call on the transcript whose other argument is an element of a block. -/
theorem ORun.psPreIn (he : OEntry c) {d : MachineData} (h : ORun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {Si : Nat} (hSi : Fits c Si) {b : Region} (hb : b ∈ bl) {u : Nat} (hu : u + 24 ≤ b.2) :
    PsCallPre c.rt Si σc c.ps sp' pf' c.os (hT c pv) [(rcAddr, rcSize), (b.1 + BitVec.ofNat 64 u, scalarSize)] d := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.psPre he hr hdf hSi (fs := []) (bs := [b]) (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil (List.singleton_sublist.mpr hb)
  have hw : NoWrap b.1 b.2 := (h.block_reg he hb).2.2.1
  have hs : scalarSize = 24 := rfl
  obtain ⟨q1, q2⟩ := p5
  have q2 : List.Pairwise _ (stackRegion d Si :: (rcAddr, rcSize) :: b :: (c.ps, psSize) :: (hT c pv).blocks) := q2
  obtain ⟨a1, q2⟩ := List.pairwise_cons.mp q2
  obtain ⟨a2, q2⟩ := List.pairwise_cons.mp q2
  obtain ⟨a3, q2⟩ := List.pairwise_cons.mp q2
  refine ⟨p1, p2, p3, p4, ⟨fun r hr ↦ ?_, ?_⟩, fun q ⟨r, hr, hq⟩ ↦ ?_, p7⟩
  · have q1 : ∀ r ∈ (stackRegion d Si :: (rcAddr, rcSize) :: b :: (c.ps, psSize) :: (hT c pv).blocks), NoWrap r.1 r.2 := q1
    have hr : r ∈ stackRegion d Si :: (rcAddr, rcSize) :: (b.1 + BitVec.ofNat 64 u, scalarSize) :: (c.ps, psSize) :: (hT c pv).blocks := hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact q1 _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact q1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases List.mem_cons.mp hr with rfl | hr
    · show NoWrap (b.1 + BitVec.ofNat 64 u) 24
      unfold NoWrap at hw ⊢
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · exact q1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · show List.Pairwise _ (stackRegion d Si :: (rcAddr, rcSize) :: (b.1 + BitVec.ofNat 64 u, scalarSize) :: (c.ps, psSize) :: (hT c pv).blocks)
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ apart_in (a3 r hr) hw hu (show 0 < 24 by decide), q2⟩⟩⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact a1 _ (List.mem_cons_self ..)
      rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.symm (apart_in (Or.symm (a1 b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) hw hu (show 0 < 24 by decide))
      · exact a1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.symm (apart_in (Or.symm (a2 b (List.mem_cons_self ..))) hw hu (show 0 < 24 by decide))
      · exact a2 r (List.mem_cons_of_mem _ hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact p6 q ⟨_, List.mem_cons_self .., hq⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact p6 q ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hq⟩
    · rw [List.mem_singleton.mp hr] at hq
      exact p6 q ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), inRange_sub hq hu⟩

section
variable {R : MachineState → Prop}

/-- **A call of `add_scalar`** on the element at `a` in the block `b` of the run. Its other end is a failed allocation. -/
theorem ORun.addScalarIn (hadd : AddScalarAt c.rt S) (hSi : Fits c (addScalarStack S)) (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! addScalarSym) (hdi : reg st.data .rdi = c.ps) {b : Region} (hb : b ∈ bl) {u : Nat} (hsi : reg st.data .rsi = b.1 + BitVec.ofNat 64 u) (hu : u + 24 ≤ b.2)
    {x : E} (hx : BytesAt st.data.dmem (b.1 + BitVec.ofNat 64 u) x.toBytes) (hgr : sp'.ground = none) (hlen : pf'.length < 2 ^ 61) (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' pv', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → ORun c lines bl (observed sp' x) (pf' ++ x.toBytes) pv' σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st.data σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hP := h.psPreIn he hr hdf hSi hb hu
  have hpre : AddScalarPre c.rt S σc sp' pf' c.os (hT c pv) x st.data := ⟨by rw [hdi, hsi]; exact hP, h.rcAt he, hgr, by rw [hsi]; exact hx⟩
  have hrun := hadd σc sp' pf' c.os (hT c pv) x hlen st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨σ', pv', hpost, hps, hsw, hmv, hno, hdj, hdf'⟩, hhk⟩ | hab'
  · rw [hdi] at hpost hps hno hdj
    have hF := frame_of_rel (W := InRange c.ps psSize) (G := InRegions (pv.block 1 ++ [])) hpost (fun q hq ↦ hq.imp_right fun hq ↦ hq.elim (fun h ↦ by rw [List.append_nil]; exact h) False.elim)
      (fun q hq ↦ by rw [List.append_nil]; exact hq) (fun q hq ho ↦ hno q ⟨_, List.mem_singleton_self _, hq⟩ ho) hhk
    have hfr : ∀ b ∈ pv'.block 1 ++ [], b ∈ pv.block 1 ++ [] ∨ ∀ q, InRange b.1 b.2 q → Born σc st.data.dmem q ∨ InRegions (pv.block 1 ++ []) q := fun b hb ↦ by
      rw [List.append_nil] at hb ⊢
      rcases hmv with e | hH
      · exact .inl (e ▸ hb)
      · refine .inr fun q hq ↦ ?_
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
        exact or_assoc.mpr ((hH b hb).2.2 i hi).1
    obtain ⟨a1, a2⟩ := h.moved (D := fun _ ↦ False) (gone := []) (keep := bl) (nb := []) (pv' := pv') he hr hdf hSi hF h2 hdf' (List.mem_singleton_self _) (fun q hq ↦ .inr (.inl hq))
      (fun _ hq ↦ hq.elim) (fun _ hb ↦ absurd hb List.not_mem_nil) (List.Sublist.refl _) (fun _ _ ↦ List.not_mem_nil) hps (by rw [List.append_nil, List.append_nil]; exact hsw)
      hfr (by rw [List.append_nil]; exact block_pair _ _)
    rw [List.append_nil] at a2
    exact cont st' σ' pv' h1 hpost.regs a1 (a2.sub fun q hq ↦ ⟨hq.1, hq.2.1, fun h' ↦ hq.2.2 (h'.resolve_right id)⟩)
  · exact .done _ (hab st' hab' hre)

end

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.free_vec
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.rustAlloc
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.addScalarIn
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.esAt_of
