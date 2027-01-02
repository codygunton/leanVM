module

public import ProverAsm.Runtime.LibcWitness.Pinned.Lib
public import ProverAsm.Witness.LibHost
import ProverAsm.Heavy

/-!
# A host of the pinned functions, with stand-ins for the pool's three

`LibHost.libHost` has the pinned functions, the data labels and the witness's C library, whose stand-ins have labels of
their own. Here the functions `gone` (the pool's `drain` and the setups of `TOPOLOGY` and `POOL`) are left out, and the
stand-ins are at their labels:

- `drain` is the library's (`standLib`): one claim of all tasks on the caller's thread;
- `TOPOLOGY`'s setup is a jump to `abort` (`stopAt`), `POOL`'s one to `alloc::handle_alloc_error`.

`stand_ok`: the labels of such a host are good if those of the host with the pinned functions are. No check of the
labels runs again. `runtime_pinned`: all of `RuntimeContracts` holds on it, with the pinned `Once::call`.

**The stand-ins are not the pinned functions.** The pinned `drain` needs real threads. The setups' contracts let a setup
stop, as its allocations can fail; here it always stops. So this host is a witness for a run whose pool is ready. The
setups run to their return on another host (`LibcWitness/SetupRun.lean`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem NativeRustc.ElfWitness ProverAsm.Runtime
open ProverAsm.Witness ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost

@[expose] public section

/-- A stand-in for the function `l`: a jump to `t`. -/
def jumpTo (l t : Label) : List Directive :=
  [.label l, .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label t) .after_current_instruction))))]

/-- A setup that stops: a jump to `abort`. -/
abbrev stopAt (l : Label) : List Directive := jumpTo l "abort"

/-- The two setups, both stopping: `POOL`'s goes to the function for a failed allocation, one of its named ends. -/
def stops : Program := stopAt topologyInitLabel ++ jumpTo poolInitLabel handleAllocErrorLabel

/-- The labels of the stand-ins. -/
def standLabels : List Label := [topologyInitLabel, poolInitLabel, drainLabel]

/-- The library with its `drain` at the label of the pinned one, the setups that stop, and the program `R`. -/
def standLib (lt lo lp : Option String) (R : Program) : Program :=
  (stops ++ libcOf { topology := lt, once := lo, pool := lp }) ++ R

/-- The functions without those of `gone`. -/
def dropFns (gone fns : List Fn) : List Fn := fns.filter fun f ↦ decide (f.sym ∉ gone.map (·.sym))

end

public section

/-! ## The labels -/

/-- The library's part before its `drain` and the part after it do not depend on the label of `drain`. -/
theorem libcOf_drain (lt lo lp : Option String) : ∃ A C : Program, ∀ d : Option String,
    libcOf { topology := lt, drain := d, once := lo, pool := lp } = A ++ (named d dr0 ++ C) := by
  refine ⟨((blocksOf { topology := lt, once := lo, pool := lp }).take 51).flatten,
    ((blocksOf { topology := lt, once := lo, pool := lp }).drop 52).flatten, fun d ↦ ?_⟩
  have h : blocksOf { topology := lt, drain := d, once := lo, pool := lp } =
      (blocksOf { topology := lt, once := lo, pool := lp }).take 51 ++
        (named d dr0 :: (blocksOf { topology := lt, once := lo, pool := lp }).drop 52) := rfl
  unfold libcOf
  rw [h, List.flatten_append, List.flatten_cons]

theorem labels_stops : progLabels stops = [topologyInitLabel, poolInitLabel] := rfl

theorem labels_dr0 : progLabels (named none dr0) = [drainLabel] := rfl

theorem labels_named (s : String) : progLabels (named (some s) dr0) = [s] := rfl

theorem stand_nodup : standLabels.Nodup := by decide +kernel

theorem stand_own : ∀ l ∈ standLabels, ownOf l = labelKey l := by decide +kernel

variable {lt lo lp : Option String} {s : String} {R : Program}

/-- **The labels of the stand-ins' library**: those of the library with other labels, and the three. -/
theorem stand_labels (h : (progLabels (libcOf { topology := lt, drain := some s, once := lo, pool := lp } ++ R)).Nodup)
    (hx : ∀ l ∈ standLabels, l ∉ progLabels (libcOf { topology := lt, drain := some s, once := lo, pool := lp } ++ R)) :
    (progLabels (standLib lt lo lp R)).Nodup ∧ ∀ l ∈ progLabels (standLib lt lo lp R), l ∈ standLabels ∨
      l ∈ progLabels (libcOf { topology := lt, drain := some s, once := lo, pool := lp } ++ R) := by
  obtain ⟨A, C, hA⟩ := libcOf_drain lt lo lp
  have e1 : progLabels (libcOf { topology := lt, drain := some s, once := lo, pool := lp } ++ R) =
      progLabels A ++ s :: (progLabels C ++ progLabels R) := by
    rw [hA, progLabels_append, progLabels_append, progLabels_append, labels_named, List.append_assoc, List.append_assoc]
    rfl
  have e2 : progLabels (standLib lt lo lp R) =
      topologyInitLabel :: poolInitLabel :: (progLabels A ++ drainLabel :: (progLabels C ++ progLabels R)) := by
    unfold standLib
    rw [hA none, progLabels_append, progLabels_append, progLabels_append, progLabels_append, labels_stops, labels_dr0]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [e1] at h hx
  rw [e1, e2]
  have hs := stand_nodup
  unfold standLabels at hs hx ⊢
  refine ⟨?_, fun l hl ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp, forall_eq,
      List.mem_append, List.nodup_append] at hs h hx ⊢
    obtain ⟨⟨t1, t2, t3, t4⟩, ⟨p1, p2, p3, p4⟩, d1, d2, d3, d4⟩ := hx
    obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := h
    exact ⟨⟨hs.1.1, t1, hs.1.2, t3, t4⟩, ⟨p1, hs.2.1, p3, p4⟩, h1, ⟨⟨d3, d4⟩, h4⟩, fun a ha ↦
      ⟨fun e ↦ d1 (e ▸ ha), (h5 a ha).2⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hl ⊢
    rcases hl with h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inl (.inr (.inr h))
    · exact .inr (.inr (.inr h))

/-! ## The functions that are left out -/

variable {cells fns gone : List Fn} {L : List Label}

theorem drop_sublist : (dropFns gone fns).Sublist fns := List.filter_sublist

theorem mem_drop {f : Fn} : f ∈ dropFns gone fns ↔ f ∈ fns ∧ f.sym ∉ gone.map (·.sym) := by
  unfold dropFns
  rw [List.mem_filter, decide_eq_true_iff]

/-- Two functions with the same owner of a label are the same. -/
theorem own_unique (h : (fns.flatMap (·.own)).Nodup) {f g : Fn} (hf : f ∈ fns) (hg : g ∈ fns) {o : Nat} (h1 : o ∈ f.own)
    (h2 : o ∈ g.own) : f = g := by
  have hp := (List.pairwise_flatMap.mp h).2
  rcases pairwise_total hp hf hg with h | h | h
  · exact h
  · exact absurd rfl (h o h1 o h2)
  · exact absurd rfl (h o h2 o h1)

theorem own_drop (h : ((cells ++ fns).flatMap (·.own)).Nodup) :
    ((cells ++ dropFns gone fns).flatMap (·.own)).Nodup := by
  obtain ⟨h1, h2⟩ := List.pairwise_flatMap.mp h
  have hs : (cells ++ dropFns gone fns).Sublist (cells ++ fns) := (List.Sublist.refl cells).append drop_sublist
  exact List.pairwise_flatMap.mpr ⟨fun a ha ↦ h1 a (hs.subset ha), h2.sublist hs⟩

theorem own_sub {o : Nat} (h : o ∈ (cells ++ dropFns gone fns).flatMap (·.own)) :
    o ∈ (cells ++ fns).flatMap (·.own) := by
  obtain ⟨f, hf, ho⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨f, ((List.Sublist.refl cells).append drop_sublist).subset hf, ho⟩

/-- No function that stays owns the symbol of one that is left out. -/
theorem own_gone (h : ((cells ++ fns).flatMap (·.own)).Nodup) {f : Fn} (hf : f ∈ fns) (hg : f ∈ gone) :
    labelKey f.sym ∉ (cells ++ dropFns gone fns).flatMap (·.own) := fun hm ↦ by
  obtain ⟨g, hg', ho⟩ := List.mem_flatMap.mp hm
  have hfo : labelKey f.sym ∈ f.own := List.mem_cons_self
  rcases List.mem_append.mp hg' with hc | hc
  · rw [List.flatMap_append] at h
    exact (List.pairwise_append.mp h).2.2 _ (List.mem_flatMap.mpr ⟨g, hc, ho⟩) _
      (List.mem_flatMap.mpr ⟨f, hf, hfo⟩) rfl
  · rw [List.flatMap_append] at h
    obtain ⟨h1, h2⟩ := mem_drop.mp hc
    obtain rfl := own_unique (List.pairwise_append.mp h).2.1 h1 hf ho hfo
    exact h2 (List.mem_map.mpr ⟨_, hg, rfl⟩)

theorem bytes_drop (gone : List Fn) : ∀ fns : List Fn, bytes (joined (dropFns gone fns)) ≤ bytes (joined fns)
  | [] => Nat.le_refl _
  | f :: fns => by
    have ih := bytes_drop gone fns
    unfold dropFns at ih ⊢
    rw [List.filter_cons]
    split
    · rw [joined_cons, joined_cons, bytes_append, bytes_append]
      omega
    · rw [joined_cons, bytes_append]
      omega

theorem drop_bytes (h : bytes (joined (cells ++ fns)) ≤ PlaceHost.dataAt) :
    bytes (joined (cells ++ dropFns gone fns)) ≤ PlaceHost.dataAt := by
  have := bytes_drop gone fns
  rw [joined_append, bytes_append] at h ⊢
  omega

theorem joined_mem : ∀ {fs : List Fn} {l : Label}, l ∈ progLabels (joined fs) → ∃ f ∈ fs, l ∈ progLabels f.code
  | [], _, h => absurd h List.not_mem_nil
  | f :: fs, l, h => by
    rw [joined_cons, progLabels_append] at h
    rcases List.mem_append.mp h with h | h
    · exact ⟨f, List.mem_cons_self, h⟩
    · obtain ⟨g, hg, h'⟩ := joined_mem h
      exact ⟨g, List.mem_cons_of_mem _ hg, h'⟩

/-- **A label that no left-out function owns is still there.** -/
theorem drop_label (h : ((cells ++ fns).flatMap (·.own)).Nodup) (hg : ∀ f ∈ gone, f ∈ fns) {l : Label}
    (hl : l ∈ progLabels (joined fns)) (hn : ownOf l ∉ gone.flatMap (·.own)) :
    l ∈ progLabels (joined (dropFns gone fns)) := by
  obtain ⟨f, hf, h1⟩ := joined_mem hl
  refine joined_label h1 (mem_drop.mpr ⟨hf, fun hm ↦ ?_⟩)
  obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
  rw [List.flatMap_append] at h
  obtain rfl := own_unique (o := labelKey f.sym) (List.pairwise_append.mp h).2.1 hf (hg g hg') List.mem_cons_self
    (by rw [← e]; exact List.mem_cons_self)
  exact hn (List.mem_flatMap.mpr ⟨_, hg', f.sound.2.1 l h1⟩)

/-- **The premises on the labels hold with the stand-ins**, if they hold with the pinned functions. -/
theorem stand_ok
    (h : LibHost.LibOk (cells ++ fns) L (libcOf { topology := lt, drain := some s, once := lo, pool := lp } ++ R))
    (hg : ∀ f ∈ gone, f ∈ fns) (hs : ∀ l ∈ standLabels, l ∈ gone.map (·.sym)) :
    LibHost.LibOk (cells ++ dropFns gone fns) L (standLib lt lo lp R) := by
  have key : ∀ l ∈ standLabels, ownOf l ∈ (cells ++ fns).flatMap (·.own) ∧
      ownOf l ∉ (cells ++ dropFns gone fns).flatMap (·.own) := fun l hl ↦ by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp (hs l hl)
    rw [stand_own l hl, ← e]
    exact ⟨List.mem_flatMap.mpr ⟨f, List.mem_append_right _ (hg f hf), List.mem_cons_self⟩, own_gone h.own (hg f hf) hf⟩
  obtain ⟨h1, h2⟩ := stand_labels h.nodup fun l hl hm ↦ h.code l hm (key l hl).1
  exact {
    own := own_drop h.own
    data := fun l hl hm ↦ h.data l hl (own_sub hm)
    nodup := h1
    code := fun l hl ↦ (h2 l hl).elim (fun hl ↦ (key l hl).2) fun hl hm ↦ h.code l hl (own_sub hm)
    off := fun l hl ↦ (h2 l hl).elim (fun hl hm ↦ h.data l hm (key l hl).1) (h.off l) }

/-! ## The contracts -/

section
variable [Host] {k kc ks ko kt B : Nat}

/-- **A jump gets to its target.** -/
theorem jumpTo_run {l t : Label} (hp : NativeRustcX64.Placed (jumpTo l t) k) (m : MachineData) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! t) ⟨m, Kraken.label! l⟩ := by
  rw [show Kraken.label! l = Host.addrOf k from hp.label (j := 0) rfl]
  have hx : exec (jumpTo l t) (init []) = some (init [], .jump t) := rfl
  exact exec_at (st := ⟨m, Host.addrOf k⟩) hp.1 hx (Env.wf_nil _) (fun _ h ↦ nomatch h) rfl (match_nil _) fun st _ hpc ↦ .done _ hpc

/-- A setup that stops meets each contract that lets it stop. -/
theorem stopAt_spec {l : Label} (hp : NativeRustcX64.Placed (stopAt l) k) {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} : SpecOrStop (Kraken.label! l) P Q := fun m _ ↦
  (jumpTo_run hp m).mono fun _ hpc ↦ .inr ⟨"abort", by decide +kernel, hpc⟩

/-- **The runtime's contracts hold on each host that places the library, rustc's `memcpy` and `memset`, the pinned
`Once::call`, and the stand-ins** for `drain` and the two setups at the labels of the pinned functions: at every stack
`Sw` of the workers. -/
theorem runtime_pinned (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (ht : NativeRustcX64.Placed (stopAt topologyInitLabel) kt) {kq : Nat}
    (hq : NativeRustcX64.Placed (jumpTo poolInitLabel handleAllocErrorLabel) kq) (hR : Host.refuses := by trivial) {S : Nat} (hf : RuntimeFits (wrt B) S) (Sw off : Nat) :
    RuntimeContracts (wrt B) S Sw (BitVec.ofNat 64 tlsBase)
      (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) off :=
  have C := cContracts (B := B) (S := S) hp hno hc hs
  ⟨⟨hf, rfl, C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake,
    C.tls, C.plt, C.log10, C.cxa, fun _ m _ ↦ (jumpTo_run ht m).mono fun _ h ↦ .inr (.stop ⟨"abort", by decide +kernel, h⟩), fun _ _ m _ ↦ (jumpTo_run hq m).mono fun _ h ↦ .inr (.alloc ⟨.inl h, hR⟩), drain_pinned hp hno hc hs ho,
    OnceWalk.onceCall_spec ho⟩, fun _ _ _ ↦ drain_pinned hp hno hc hs ho, fun _ ↦ OnceWalk.onceCall_spec ho⟩

end

end

#guard_axioms stand_ok
#guard_axioms drop_label
#guard_axioms runtime_pinned

end ProverAsm.Runtime.LibcWitness
