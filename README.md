<!--
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-->

# Abstract User Spec

An ISA-independent Rocq spec of threads on a capability machine, with proofs
of thread isolation, confidentiality and noninterference.

## Model

- **Instructions** are arbitrary: any instruction may change registers and
  memory in any way, as long as everything it reads, writes or produces is
  reachable from the caps it holds (`ExecValid` in [Machine.v](Machine.v)).
- **Threads** have registers, a stack and a trusted stack. They enter the
  system through atomic **system operations**: `CompartmentCall`,
  `CompartmentReturn`, `Fault`, and five helper functions (`GetThreadId`,
  `HasTrustedStackSpace`, `RecoverStack`, `ClearHandling` and
  `ResetFaults`). These are the atomic spec of the
  nano-kernel's system calls, which are implemented over CHERIoT, and proved to
  refine this spec, in [CheriotKernel](https://github.com/OpenSeCura/CheriotKernel).
- **The system** is just the threads' state. A step is a step of any one
  thread, or an external event: a step of one device or of spill memory,
  which can happen at any time. This differs considerably from
  [cheriot-rtos](https://github.com/CHERIoT-Platform/cheriot-rtos), which
  inspired it: for example, here interrupts are never turned off. That would
  be needed only to switch threads, which is modeled implicitly rather than
  as a separate operation.

## Proven

[MainTheorems.v](MainTheorems.v) lists the main theorems. They are proved in the
files named below.

- Thread isolation ([ThreadIsolation.v](ThreadIsolation.v)), with the
  invariant preserved ([ThreadInvariantPreserved.v](ThreadInvariantPreserved.v)).
- Thread confidentiality and noninterference ([ThreadConfidentiality.v](ThreadConfidentiality.v)).
- Noninterference for any number of steps of one thread, in terms of the caps
  it can ever reach ([EverReach.v](EverReach.v)), and the same for a group of
  threads and external events ([GroupEverReach.v](GroupEverReach.v)).
- Isolation and confidentiality for a group ([EverWrites.v](EverWrites.v) and
  [GroupEverReach.v](GroupEverReach.v)): while nothing in it steps, its threads
  and the memory that only it can write stay the same, and what it has does not
  affect anything else.
- Any number of steps change only the memory that the threads and external
  events taking them can ever write, and never the registers, stack or trusted
  stack of a thread that does not step ([EverWrites.v](EverWrites.v)).
- If nothing outside a group of threads and devices can ever write memory that
  the group depends on, and the group never stores a cap where something outside
  can load it, then nothing outside affects the group while running at the same
  time, except through the global registers, the order in which the group's
  threads and devices step, and its devices' events ([Isolate.v](Isolate.v)).
- System code is never changed or read ([SystemCode.v](SystemCode.v)).
- Read-only memory is never changed ([ReadOnly.v](ReadOnly.v)).
- Compartment call/return pass only the intended caps ([CompartmentCall.v](CompartmentCall.v)).

## Use of AI

AI was used only to write the proofs, except in [EverReach.v](EverReach.v),
[GroupEverReach.v](GroupEverReach.v), [EverWrites.v](EverWrites.v),
[Isolate.v](Isolate.v) and [MainTheorems.v](MainTheorems.v), where it
also wrote the definitions and theorem statements, which humans then reviewed
extensively. Humans wrote all the other definitions, the model and the other
theorem statements.

## Build

`make` (Rocq 9.x).

## License

Apache 2.0 ([LICENSE](LICENSE)). See [CONTRIBUTING.md](CONTRIBUTING.md).
